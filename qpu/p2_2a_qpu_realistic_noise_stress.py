#!/usr/bin/env python3
"""
Phase 2, Track P2-2A: Exact 7-Qubit Realistic Hardware Noise Stress Test
(Coherent ZZ Crosstalk + Systematic Over-Rotation + T1/T2 + Dynamical Decoupling)

Provenance & Attribution (Hard Rule #0):
  inspired_by: "@WhatMatMeans"
  Originated from the "Setspace extension of the Standard Model" schematic
  created by @WhatMatMeans (n = 2*N_CS, x_mu = (n_mu, d_mu),
  Q_Set = mu - n - d + 1 = 0, expanding 2^d ancillary Hilbert space).

Execution Policy:
  - Strictly local exact 7-qubit density-matrix simulation (dim = 2^7 = 128).
  - frontier_calls == 0. ZERO cloud or QPU submissions.
  - Positive Control C0 verifies exact parity against W2A depolarizing baseline
    (Quantinuum H2-1 SNR_LA = 87.4 -> 27.3; IBM Heron SNR_LA = 23.9 -> 8.05).
  - Evaluates pre-registered Gate 0D: SNR_LA >= 2.0 at N_shots = 4096 for M = 1..3.
"""

from __future__ import annotations

import argparse
import math
import pathlib
import time
from dataclasses import dataclass

import numpy as np


# ---------------------------------------------------------------------------
# Circuit & Hardware Topology Constants
# ---------------------------------------------------------------------------

N_QUBITS = 7  # 0..3: m[0..3], 4: c[0], 5: a[0], 6: a[1]
N_SITES = 4
M_MASS = 0.25
G_COUP = 1.0
A_LAT = 1.0
SIGNS_K = [(-1.0) ** k for k in range(N_SITES)]
NEEL_IDX = 0b1010

# Hardware coupling graph for active-spectator ZZ crosstalk:
# Matter chain m0-m1-m2-m3 + coupling spine m1-c0-a0-a1
HW_EDGES: tuple[tuple[int, int], ...] = (
    (0, 1),
    (1, 2),
    (2, 3),
    (1, 4),
    (4, 5),
    (5, 6),
)
MATTER_EDGES: tuple[tuple[int, int], ...] = ((0, 1), (1, 2), (2, 3))


# ---------------------------------------------------------------------------
# Elementary Gate Matrices
# ---------------------------------------------------------------------------

I2 = np.eye(2, dtype=np.complex128)
X = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=np.complex128)
Y = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=np.complex128)
Z = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=np.complex128)
H_GATE = np.array([[1.0, 1.0], [1.0, -1.0]], dtype=np.complex128) / math.sqrt(2.0)
CX_MAT = np.array(
    [
        [1.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 1.0],
        [0.0, 0.0, 1.0, 0.0],
    ],
    dtype=np.complex128,
)
ZZ_DIAG = np.array([1.0, -1.0, -1.0, 1.0], dtype=np.float64)
ZX_MAT = np.kron(Z, X)


def rx_mat(theta: float) -> np.ndarray:
    c, s = math.cos(0.5 * theta), math.sin(0.5 * theta)
    return np.array([[c, -1.0j * s], [-1.0j * s, c]], dtype=np.complex128)


def ry_mat(theta: float) -> np.ndarray:
    c, s = math.cos(0.5 * theta), math.sin(0.5 * theta)
    return np.array([[c, -s], [s, c]], dtype=np.complex128)


def rz_mat(theta: float) -> np.ndarray:
    return np.diag([np.exp(-0.5j * theta), np.exp(0.5j * theta)]).astype(np.complex128)


def rzz_4x4(theta: float) -> np.ndarray:
    return np.diag(np.exp(-0.5j * theta * ZZ_DIAG)).astype(np.complex128)


def cx_overrot_4x4(eps_2q: float, native_ms: bool) -> np.ndarray:
    """Over-rotated CNOT: ZX(pi/2 * (1+eps)) for Heron, ZZ(pi/2 * (1+eps)) for H2-1."""
    if eps_2q == 0.0:
        return CX_MAT
    ang = 0.25 * math.pi * eps_2q
    if native_ms:
        # CX = (I \otimes H) CZ (I \otimes H); CZ uses ZZ(pi/2) -> over-rotation exp(+i (pi/4) eps Z_c Z_t)
        over = np.diag(np.exp(1.0j * ang * ZZ_DIAG)).astype(np.complex128)
        return over @ CX_MAT
    # Superconducting CR/ECR native ZX(pi/2) -> over-rotation exp(-i (pi/4) eps Z_c X_t)
    over = math.cos(ang) * np.eye(4, dtype=np.complex128) - 1.0j * math.sin(ang) * ZX_MAT
    return over @ CX_MAT


def h_overrot(eps_1q: float) -> np.ndarray:
    if eps_1q == 0.0:
        return H_GATE
    # Physical native decomposition: Rz(pi/2) Rx(pi/2 * (1+eps)) Rz(pi/2) (global phase i*H at eps=0)
    return 1.0j * (rz_mat(0.5 * math.pi) @ rx_mat(0.5 * math.pi * (1.0 + eps_1q)) @ rz_mat(0.5 * math.pi))


# ---------------------------------------------------------------------------
# Precomputed 7-Qubit ZZ Phase Masks (128x128) for O(1) Elementwise Application
# ---------------------------------------------------------------------------

def _build_zz_signs_7q() -> dict[tuple[int, int], np.ndarray]:
    states = np.arange(128, dtype=np.int64)
    signs: dict[tuple[int, int], np.ndarray] = {}
    for i in range(N_QUBITS):
        zi = 1.0 - 2.0 * ((states >> (6 - i)) & 1)
        for j in range(i + 1, N_QUBITS):
            zj = 1.0 - 2.0 * ((states >> (6 - j)) & 1)
            signs[(i, j)] = zi * zj
    return signs


_ZZ_SIGNS_7Q = _build_zz_signs_7q()


def apply_zz_7q(rho: np.ndarray, q1: int, q2: int, theta_zz: float) -> np.ndarray:
    """Apply unitary R_ZZ(theta_zz) = exp(-i * (theta_zz/2) Z_q1 Z_q2) to (B, 128, 128)."""
    if theta_zz == 0.0:
        return rho
    pair = (q1, q2) if q1 < q2 else (q2, q1)
    s = _ZZ_SIGNS_7Q[pair]
    phases = np.exp(-0.5j * theta_zz * s)
    # rho'[r, c] = phases[r] * rho[r, c] * conj(phases[c])
    return rho * (phases[None, :, None] * phases.conj()[None, None, :])


# ---------------------------------------------------------------------------
# Fast Exact Batched 7-Qubit Density-Matrix Channel Primitives (No Matrix Build)
# ---------------------------------------------------------------------------

def apply_1q_7q(rho: np.ndarray, U: np.ndarray, q: int, p1q: float = 0.0) -> np.ndarray:
    """Apply 1Q gate U + optional depolarizing p1q to qubit q of (B, 128, 128)."""
    B = rho.shape[0]
    a = 1 << q
    b = 1 << (6 - q)
    R = rho.reshape(B, a, 2, b, 128)
    R0, R1 = R[:, :, 0, :, :], R[:, :, 1, :, :]
    Rl = np.empty_like(R)
    Rl[:, :, 0, :, :] = U[0, 0] * R0 + U[0, 1] * R1
    Rl[:, :, 1, :, :] = U[1, 0] * R0 + U[1, 1] * R1

    Rl = Rl.reshape(B, 128, a, 2, b)
    Uc = U.conj()
    C0, C1 = Rl[:, :, :, 0, :], Rl[:, :, :, 1, :]
    Rr = np.empty_like(Rl)
    Rr[:, :, :, 0, :] = Uc[0, 0] * C0 + Uc[0, 1] * C1
    Rr[:, :, :, 1, :] = Uc[1, 0] * C0 + Uc[1, 1] * C1
    res = Rr.reshape(B, 128, 128)

    if p1q > 0.0:
        rt = res.reshape(B, a, 2, b, a, 2, b)
        tr_q = rt[:, :, 0, :, :, 0, :] + rt[:, :, 1, :, :, 1, :]
        w = (4.0 / 3.0) * p1q
        res = (1.0 - w) * res
        dep = res.reshape(B, a, 2, b, a, 2, b)
        dep[:, :, 0, :, :, 0, :] += 0.5 * w * tr_q
        dep[:, :, 1, :, :, 1, :] += 0.5 * w * tr_q
    return res


def apply_2q_7q(rho: np.ndarray, G4: np.ndarray, q1: int, q2: int, p2q: float = 0.0) -> np.ndarray:
    """Apply 2Q gate G4 (in order (q1, q2)) + optional depolarizing p2q to (B, 128, 128)."""
    B = rho.shape[0]
    if q1 > q2:
        q1, q2 = q2, q1
        perm = [0, 2, 1, 3]
        G4 = G4[np.ix_(perm, perm)]
    a = 1 << q1
    b = 1 << (q2 - q1 - 1)
    c = 1 << (6 - q2)

    R = rho.reshape(B, a, 2, b, 2, c, 128)
    s = (
        R[:, :, 0, :, 0, :, :],
        R[:, :, 0, :, 1, :, :],
        R[:, :, 1, :, 0, :, :],
        R[:, :, 1, :, 1, :, :],
    )
    Rl = np.empty_like(R)
    for i in range(4):
        bi, bj = i >> 1, i & 1
        Rl[:, :, bi, :, bj, :, :] = G4[i, 0] * s[0] + G4[i, 1] * s[1] + G4[i, 2] * s[2] + G4[i, 3] * s[3]

    Rl = Rl.reshape(B, 128, a, 2, b, 2, c)
    sc = (
        Rl[:, :, :, 0, :, 0, :],
        Rl[:, :, :, 0, :, 1, :],
        Rl[:, :, :, 1, :, 0, :],
        Rl[:, :, :, 1, :, 1, :],
    )
    Gc = G4.conj()
    Rr = np.empty_like(Rl)
    for i in range(4):
        bi, bj = i >> 1, i & 1
        Rr[:, :, :, bi, :, bj, :] = Gc[i, 0] * sc[0] + Gc[i, 1] * sc[1] + Gc[i, 2] * sc[2] + Gc[i, 3] * sc[3]
    res = Rr.reshape(B, 128, 128)

    if p2q > 0.0:
        rt = res.reshape(B, a, 2, b, 2, c, a, 2, b, 2, c)
        tr12 = (
            rt[:, :, 0, :, 0, :, :, 0, :, 0, :]
            + rt[:, :, 0, :, 1, :, :, 0, :, 1, :]
            + rt[:, :, 1, :, 0, :, :, 1, :, 0, :]
            + rt[:, :, 1, :, 1, :, :, 1, :, 1, :]
        )
        w = (16.0 / 15.0) * p2q
        res = (1.0 - w) * res
        dep = res.reshape(B, a, 2, b, 2, c, a, 2, b, 2, c)
        for k in range(4):
            bi, bj = k >> 1, k & 1
            dep[:, :, bi, :, bj, :, :, bi, :, bj, :] += 0.25 * w * tr12
    return res


def apply_t1_t2_7q(rho: np.ndarray, q: int, dt: float, t1: float, t2: float) -> np.ndarray:
    """Exact amplitude damping (T1) + pure dephasing (T_phi) Kraus channel on qubit q."""
    if dt <= 0.0 or (math.isinf(t1) and math.isinf(t2)):
        return rho

    gamma1 = 0.0 if math.isinf(t1) else (1.0 - math.exp(-dt / t1))
    # Pure dephasing rate: 1/T_phi = max(0, 1/T2 - 1/(2*T1))
    inv_t1 = 0.0 if math.isinf(t1) else (1.0 / t1)
    inv_t2 = 0.0 if math.isinf(t2) else (1.0 / t2)
    inv_tphi = max(0.0, inv_t2 - 0.5 * inv_t1)
    coh_phi = math.exp(-dt * inv_tphi)  # off-diagonal multiplier from pure dephasing
    coh_total = math.sqrt(1.0 - gamma1) * coh_phi  # = exp(-dt / T2)

    B = rho.shape[0]
    a = 1 << q
    b = 1 << (6 - q)
    out = rho.copy()
    rt = out.reshape(B, a, 2, b, a, 2, b)

    if gamma1 > 0.0:
        # |0><0| += gamma1 * |1><1|, |1><1| *= (1 - gamma1)
        r11 = rt[:, :, 1, :, :, 1, :].copy()
        rt[:, :, 0, :, :, 0, :] += gamma1 * r11
        rt[:, :, 1, :, :, 1, :] = (1.0 - gamma1) * r11
    if coh_total < 1.0:
        rt[:, :, 0, :, :, 1, :] *= coh_total
        rt[:, :, 1, :, :, 0, :] *= coh_total
    return out


def apply_idle_t1_t2_subset(rho: np.ndarray, qubits: tuple[int, ...], dt: float, t1: float, t2: float) -> np.ndarray:
    if dt <= 0.0 or (math.isinf(t1) and math.isinf(t2)):
        return rho
    for q in qubits:
        rho = apply_t1_t2_7q(rho, q, dt, t1, t2)
    return rho


# ---------------------------------------------------------------------------
# Noise Profile Specification
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class NoiseProfile:
    name: str
    native_ms: bool
    p1q: float
    p2q: float
    p_mcmr: float
    # Coherent ZZ crosstalk (radians for exp(-i (theta/2) Z_i Z_j))
    theta_zz_2q: float = 0.0
    theta_zz_mcmr: float = 0.0
    # Systematic fractional over-rotation on physical 1Q and 2Q gates
    eps_1q: float = 0.0
    eps_2q: float = 0.0
    # Decoherence T1, T2 and gate/MCMR durations (seconds)
    t1: float = math.inf
    t2: float = math.inf
    t_2q: float = 0.0
    t_mcmr: float = 0.0
    # Optional dynamical decoupling during MCMR idle window: 'none', 'xy4_uniform', 'xy4_staggered'
    dd_mode: str = "none"
    # Optional static Z frequency offset (rad/cycle) during MCMR for non-Markovian T2* demonstration
    theta_z_static_mcmr: float = 0.0


# ---------------------------------------------------------------------------
# Schwinger + Setspace 7-Qubit Cycle Engine
# ---------------------------------------------------------------------------

def schwinger_pauli_coeffs(theta: float) -> tuple[list[float], dict[tuple[int, int], float]]:
    z_coeff = [0.0] * N_SITES
    zz_coeff = {(0, 1): 0.0, (0, 2): 0.0, (1, 2): 0.0}
    for k in range(N_SITES):
        z_coeff[k] += 0.5 * M_MASS * SIGNS_K[k]
    w = 0.5 * (G_COUP ** 2) * A_LAT
    for j in range(N_SITES - 1):
        c_j = theta / (2.0 * math.pi) + sum(0.5 * SIGNS_K[k] for k in range(j + 1))
        for k in range(j + 1):
            z_coeff[k] += w * c_j
        for k1 in range(j + 1):
            for k2 in range(k1 + 1, j + 1):
                zz_coeff[(k1, k2)] += w * 0.5
    return z_coeff, zz_coeff


def cycle_schedule(cycle_idx: int) -> tuple[float, float]:
    return math.pi * (0.5 + 0.4 * cycle_idx), 0.65 + 0.45 * cycle_idx


def _apply_2q_with_realistic_noise(
    rho: np.ndarray,
    G4: np.ndarray,
    q1: int,
    q2: int,
    prof: NoiseProfile,
) -> np.ndarray:
    rho = apply_2q_7q(rho, G4, q1, q2, prof.p2q)
    if prof.theta_zz_2q != 0.0:
        # Active-active ZZ
        rho = apply_zz_7q(rho, q1, q2, prof.theta_zz_2q)
        # Active-spectator ZZ on hardware-adjacent neighbors
        for u, v in HW_EDGES:
            u_in = u in (q1, q2)
            v_in = v in (q1, q2)
            if u_in != v_in:
                rho = apply_zz_7q(rho, u, v, prof.theta_zz_2q)
    if prof.t_2q > 0.0 and not (math.isinf(prof.t1) and math.isinf(prof.t2)):
        rho = apply_idle_t1_t2_subset(rho, (0, 1, 2, 3, 4, 5, 6), prof.t_2q, prof.t1, prof.t2)
    return rho


def apply_trotter_half_7q(
    rho: np.ndarray,
    theta: float,
    dt: float,
    forward: bool,
    prof: NoiseProfile,
) -> np.ndarray:
    zc, zzc = schwinger_pauli_coeffs(theta)
    hop_ang = dt / (2.0 * A_LAT)
    links = [(0, 1), (2, 3), (1, 2)]
    zz_pairs = [(0, 1), (0, 2), (1, 2)]
    cx_noisy = cx_overrot_4x4(prof.eps_2q, prof.native_ms)

    def do_diag(r: np.ndarray, sgn: float) -> np.ndarray:
        if sgn > 0:
            for q in range(N_SITES):
                r = apply_1q_7q(r, rz_mat(sgn * 2.0 * zc[q] * dt), q, 0.0)
            for q1, q2 in zz_pairs:
                ang = sgn * 2.0 * zzc[(q1, q2)] * dt
                if prof.native_ms:
                    g_zz = rzz_4x4(ang * (1.0 + prof.eps_2q))
                    r = _apply_2q_with_realistic_noise(r, g_zz, q1, q2, prof)
                else:
                    r = _apply_2q_with_realistic_noise(r, cx_noisy, q1, q2, prof)
                    r = apply_1q_7q(r, rz_mat(ang), q2, 0.0)
                    r = _apply_2q_with_realistic_noise(r, cx_noisy, q1, q2, prof)
        else:
            for q1, q2 in reversed(zz_pairs):
                ang = sgn * 2.0 * zzc[(q1, q2)] * dt
                if prof.native_ms:
                    g_zz = rzz_4x4(ang * (1.0 + prof.eps_2q))
                    r = _apply_2q_with_realistic_noise(r, g_zz, q1, q2, prof)
                else:
                    r = _apply_2q_with_realistic_noise(r, cx_noisy, q1, q2, prof)
                    r = apply_1q_7q(r, rz_mat(ang), q2, 0.0)
                    r = _apply_2q_with_realistic_noise(r, cx_noisy, q1, q2, prof)
            for q in range(N_SITES):
                r = apply_1q_7q(r, rz_mat(sgn * 2.0 * zc[q] * dt), q, 0.0)
        return r

    def do_hop(r: np.ndarray, sgn: float) -> np.ndarray:
        order = links if sgn > 0 else list(reversed(links))
        rx_m = rx_mat(-0.5 * math.pi * (1.0 + prof.eps_1q))
        rx_p = rx_mat(+0.5 * math.pi * (1.0 + prof.eps_1q))
        rz_m = rz_mat(-0.5 * math.pi)
        rz_p = rz_mat(+0.5 * math.pi)
        ry_h = ry_mat(-sgn * hop_ang * (1.0 + prof.eps_1q))
        for q1, q2 in order:
            r = apply_1q_7q(r, rx_m, q1, prof.p1q)
            r = apply_1q_7q(r, rz_m, q1, 0.0)
            r = _apply_2q_with_realistic_noise(r, cx_noisy, q1, q2, prof)
            r = apply_1q_7q(r, ry_h, q1, prof.p1q)
            r = apply_1q_7q(r, ry_h, q2, prof.p1q)
            r = _apply_2q_with_realistic_noise(r, cx_noisy, q1, q2, prof)
            r = apply_1q_7q(r, rz_p, q1, 0.0)
            r = apply_1q_7q(r, rx_p, q1, prof.p1q)
        return r

    if forward:
        rho = do_diag(rho, +1.0)
        rho = do_hop(rho, +1.0)
    else:
        rho = do_hop(rho, -1.0)
        rho = do_diag(rho, -1.0)
    return rho


def apply_coupling_7q(rho: np.ndarray, variant: str, prof: NoiseProfile, theta_c: float = 0.5 * math.pi) -> np.ndarray:
    cx_noisy = cx_overrot_4x4(prof.eps_2q, prof.native_ms)
    h_noisy = h_overrot(prof.eps_1q)
    x_noisy = rx_mat(math.pi * (1.0 + prof.eps_1q))

    # Coin rotation on c[0] (q=4)
    rho = apply_1q_7q(rho, ry_mat(theta_c * (1.0 + prof.eps_1q)), 4, prof.p1q)
    # CZ(c[0], m[1]) = H(m[1]) CX(c[0], m[1]) H(m[1])
    rho = apply_1q_7q(rho, h_noisy, 1, prof.p1q)
    rho = _apply_2q_with_realistic_noise(rho, cx_noisy, 4, 1, prof)
    rho = apply_1q_7q(rho, h_noisy, 1, prof.p1q)

    if variant == "setspace":
        rho = _apply_2q_with_realistic_noise(rho, cx_noisy, 4, 5, prof)
        rho = _apply_2q_with_realistic_noise(rho, cx_noisy, 5, 6, prof)
    elif variant == "null_c1":
        rho = apply_1q_7q(rho, x_noisy, 4, prof.p1q)
        rho = _apply_2q_with_realistic_noise(rho, cx_noisy, 4, 5, prof)
        rho = apply_1q_7q(rho, x_noisy, 4, prof.p1q)
        rho = _apply_2q_with_realistic_noise(rho, cx_noisy, 4, 6, prof)
    else:
        raise ValueError(f"Unknown variant: {variant}")
    return rho


def apply_mcmr_idle_matter(rho: np.ndarray, prof: NoiseProfile) -> np.ndarray:
    """Apply T1/T2 + coherent ZZ + optional DD on idle matter m[0..3] during MCMR window."""
    if prof.dd_mode == "none":
        if prof.theta_z_static_mcmr != 0.0:
            for q in range(N_SITES):
                rho = apply_1q_7q(rho, rz_mat(prof.theta_z_static_mcmr), q, 0.0)
        for u, v in MATTER_EDGES:
            rho = apply_zz_7q(rho, u, v, prof.theta_zz_mcmr)
        rho = apply_idle_t1_t2_subset(rho, (0, 1, 2, 3), prof.t_mcmr, prof.t1, prof.t2)
        return rho

    if prof.dd_mode == "xy4_uniform":
        # Uniform XY4 on all 4 matter qubits simultaneously: cancels Z detuning, NOT ZZ!
        dt_q = 0.25 * prof.t_mcmr
        zz_q = 0.25 * prof.theta_zz_mcmr
        zs_q = 0.25 * prof.theta_z_static_mcmr
        pulses = (
            rx_mat(math.pi * (1.0 + prof.eps_1q)),
            ry_mat(math.pi * (1.0 + prof.eps_1q)),
            rx_mat(-math.pi * (1.0 + prof.eps_1q)),
            ry_mat(-math.pi * (1.0 + prof.eps_1q)),
        )
        for p_mat in pulses:
            if zs_q != 0.0:
                for q in range(N_SITES):
                    rho = apply_1q_7q(rho, rz_mat(zs_q), q, 0.0)
            for u, v in MATTER_EDGES:
                rho = apply_zz_7q(rho, u, v, zz_q)
            rho = apply_idle_t1_t2_subset(rho, (0, 1, 2, 3), dt_q, prof.t1, prof.t2)
            for q in range(N_SITES):
                rho = apply_1q_7q(rho, p_mat, q, prof.p1q)
        return rho

    if prof.dd_mode == "xy4_staggered":
        # Bipartite staggered echo/CPMG: A={0,2} at T/4, 3T/4; B={1,3} at T/2, T
        # Cancels BOTH single-qubit static Z detuning AND nearest-neighbor ZZ crosstalk,
        # while +/- pulse signs cancel systematic 1Q over-rotation!
        dt_q = 0.25 * prof.t_mcmr
        zz_q = 0.25 * prof.theta_zz_mcmr
        zs_q = 0.25 * prof.theta_z_static_mcmr
        xp = rx_mat(math.pi * (1.0 + prof.eps_1q))
        xm = rx_mat(-math.pi * (1.0 + prof.eps_1q))
        yp = ry_mat(math.pi * (1.0 + prof.eps_1q))
        ym = ry_mat(-math.pi * (1.0 + prof.eps_1q))
        steps = [
            ((0, 2), xp),
            ((1, 3), yp),
            ((0, 2), xm),
            ((1, 3), ym),
        ]
        for qs, p_mat in steps:
            if zs_q != 0.0:
                for q in range(N_SITES):
                    rho = apply_1q_7q(rho, rz_mat(zs_q), q, 0.0)
            for u, v in MATTER_EDGES:
                rho = apply_zz_7q(rho, u, v, zz_q)
            rho = apply_idle_t1_t2_subset(rho, (0, 1, 2, 3), dt_q, prof.t1, prof.t2)
            for q in qs:
                rho = apply_1q_7q(rho, p_mat, q, prof.p1q)
        return rho

    raise ValueError(f"Unknown dd_mode: {prof.dd_mode}")


# ---------------------------------------------------------------------------
# Exact Multi-Cycle 7-Qubit Trajectory Propagation (M = 1..max_M)
# ---------------------------------------------------------------------------

def evaluate_7q_exact(
    variant: str,
    max_M: int,
    prof: NoiseProfile,
    theta_c: float = 0.5 * math.pi,
) -> dict[int, dict]:
    """Exact 7-qubit (128x128) density-matrix propagation across M = 1..max_M cycles."""
    p_ro = 0.5 * prof.p_mcmr
    p_rst = 0.5 * prof.p_mcmr
    rho_1rst = np.diag([1.0 - p_rst, p_rst]).astype(np.complex128)
    rho_ca_init = np.kron(np.kron(rho_1rst, rho_1rst), rho_1rst)  # 8x8

    R1 = np.array([[1.0 - p_ro, p_ro], [p_ro, 1.0 - p_ro]], dtype=np.float64)
    R3 = np.kron(np.kron(R1, R1), R1)  # 8x8 readout confusion

    neel_readout_weights = np.array(
        [((1.0 - p_ro) ** (4 - bin(s ^ NEEL_IDX).count("1"))) * (p_ro ** bin(s ^ NEEL_IDX).count("1"))
         for s in range(16)],
        dtype=np.float64,
    )

    y_meta = []
    for y in range(8):
        c_b = (y >> 2) & 1
        a0_b = (y >> 1) & 1
        a1_b = y & 1
        dn = 1 - 2 * c_b
        dd = a0_b + a1_b
        dq = 1 - dn - dd
        is_zero = (a0_b == 0 and a1_b == 0)
        y_meta.append((dq, is_zero))

    rho0_m = np.zeros((16, 16), dtype=np.complex128)
    rho0_m[NEEL_IDX, NEEL_IDX] = 1.0
    buckets: dict[tuple[int, bool], np.ndarray] = {(0, True): rho0_m}
    results: dict[int, dict] = {}

    for cyc in range(1, max_M + 1):
        keys = list(buckets.keys())
        B = len(keys)
        # Tensor each 16x16 matter bucket with 8x8 reset ancilla state -> (B, 128, 128)
        rho_m_batch = np.stack([buckets[k] for k in keys], axis=0)
        rho_7q = np.einsum("Bij,kl->Bikjl", rho_m_batch, rho_ca_init).reshape(B, 128, 128)

        th_t, dt_t = cycle_schedule(cyc)
        rho_7q = apply_trotter_half_7q(rho_7q, th_t, dt_t, True, prof)
        rho_7q = apply_coupling_7q(rho_7q, variant, prof, theta_c=theta_c)
        rho_7q = apply_trotter_half_7q(rho_7q, th_t, dt_t, False, prof)
        rho_7q = apply_mcmr_idle_matter(rho_7q, prof)

        # Project (c, a0, a1) onto 8 outcomes & fold in readout confusion R3
        rt = rho_7q.reshape(B, 16, 8, 16, 8)
        # true_m[B, b, m_r, m_c]
        true_m = np.einsum("Bmbnb->Bbmn", rt)
        obs_m = np.einsum("yb,Bbmn->Bymn", R3, true_m)

        next_buckets: dict[tuple[int, bool], np.ndarray] = {}
        for idx_b, (q_cur, all_z_cur) in enumerate(keys):
            for y in range(8):
                mat_y = obs_m[idx_b, y]
                if float(np.max(np.abs(mat_y))) < 1e-16:
                    continue
                dq, is_z = y_meta[y]
                k_new = (q_cur + dq, all_z_cur and is_z)
                if k_new in next_buckets:
                    next_buckets[k_new] += mat_y
                else:
                    next_buckets[k_new] = mat_y.copy()
        buckets = next_buckets

        # Moments & conditional survival
        p_tot = 0.0
        exp_q2 = 0.0
        exp_q4 = 0.0
        l_uncond = 0.0
        p_all_zero = 0.0
        l_num_all_zero = 0.0
        p_non_zero = 0.0
        l_num_non_zero = 0.0

        for (q_mu, all_z), mat in buckets.items():
            diag_p = np.real(np.diag(mat))
            p_b = float(np.sum(diag_p))
            if p_b <= 0.0:
                continue
            l_b = float(np.dot(diag_p, neel_readout_weights))
            p_tot += p_b
            exp_q2 += p_b * (q_mu ** 2)
            exp_q4 += p_b * (q_mu ** 4)
            l_uncond += l_b
            if all_z:
                p_all_zero += p_b
                l_num_all_zero += l_b
            else:
                p_non_zero += p_b
                l_num_non_zero += l_b

        assert abs(p_tot - 1.0) < 1e-9, f"Trace drift in {prof.name} cyc={cyc}: {p_tot}"
        var_q2 = max(0.0, exp_q4 - exp_q2 ** 2)
        l_given_zero = l_num_all_zero / p_all_zero if p_all_zero > 1e-12 else 0.0
        l_given_nonzero = l_num_non_zero / p_non_zero if p_non_zero > 1e-12 else 0.0
        var_cond_zero = (l_given_zero * (1.0 - l_given_zero)) / max(p_all_zero, 1e-12)
        var_cond_nonzero = (l_given_nonzero * (1.0 - l_given_nonzero)) / max(p_non_zero, 1e-12)

        results[cyc] = {
            "M": cyc,
            "exp_Q2": exp_q2,
            "var_Q2_per_shot": var_q2,
            "L_uncond": l_uncond,
            "P_all_zero": p_all_zero,
            "L_given_all_zero": l_given_zero,
            "L_given_non_zero": l_given_nonzero,
            "contrast_LA": l_given_zero - l_given_nonzero,
            "var_LA_scaled": var_cond_zero + var_cond_nonzero,
        }
    return results


def _scale_profile(prof: NoiseProfile, factor: float) -> NoiseProfile:
    """Scale stochastic & drifting hardware error rates by `factor` (holding fixed eps_rot)."""
    return NoiseProfile(
        name=prof.name,
        native_ms=prof.native_ms,
        p1q=factor * prof.p1q,
        p2q=factor * prof.p2q,
        p_mcmr=factor * prof.p_mcmr,
        theta_zz_2q=factor * prof.theta_zz_2q,
        theta_zz_mcmr=factor * prof.theta_zz_mcmr,
        eps_1q=prof.eps_1q,
        eps_2q=prof.eps_2q,
        t1=prof.t1 / factor if (factor > 0.0 and not math.isinf(prof.t1)) else math.inf,
        t2=prof.t2 / factor if (factor > 0.0 and not math.isinf(prof.t2)) else math.inf,
        t_2q=prof.t_2q,
        t_mcmr=prof.t_mcmr,
        dd_mode=prof.dd_mode,
        theta_z_static_mcmr=factor * prof.theta_z_static_mcmr,
    )


def compute_snr_metrics(
    prof: NoiseProfile,
    n_shots: int = 4096,
    max_M: int = 4,
    drift_frac: float = 0.20,
    include_c1: bool = True,
) -> dict[int, dict]:
    """Compute exact SNR_LA (and SNR_Q2 if include_c1) with shot + 20% systematic drift."""
    f_hi = 1.0 + drift_frac
    f_lo = max(0.0, 1.0 - drift_frac)
    p_hi = _scale_profile(prof, f_hi)
    p_lo = _scale_profile(prof, f_lo)

    s_nom = evaluate_7q_exact("setspace", max_M, prof)
    s_hi = evaluate_7q_exact("setspace", max_M, p_hi)
    s_lo = evaluate_7q_exact("setspace", max_M, p_lo)

    if include_c1:
        c_nom = evaluate_7q_exact("null_c1", max_M, prof)
        c_hi = evaluate_7q_exact("null_c1", max_M, p_hi)
        c_lo = evaluate_7q_exact("null_c1", max_M, p_lo)
    else:
        c_nom = c_hi = c_lo = None

    out: dict[int, dict] = {}
    for m in range(1, max_M + 1):
        d_la = s_nom[m]["contrast_LA"]
        sig_shot_la = math.sqrt(s_nom[m]["var_LA_scaled"] / n_shots)
        sig_sys_la = 0.5 * abs(s_hi[m]["contrast_LA"] - s_lo[m]["contrast_LA"])
        sig_tot_la = math.sqrt(sig_shot_la ** 2 + sig_sys_la ** 2)
        # Positive-contrast signed SNR: if contrast flips <= 0, SNR_LA = 0.0 (Gate 0D fails)
        snr_la = (d_la / sig_tot_la) if (d_la > 0.0 and sig_tot_la > 0.0) else (float("inf") if d_la > 0 else 0.0)

        row = {
            "M": m,
            "L_set_zero": s_nom[m]["L_given_all_zero"],
            "L_set_nonzero": s_nom[m]["L_given_non_zero"],
            "P_all_zero": s_nom[m]["P_all_zero"],
            "Delta_LA": d_la,
            "sig_shot_LA": sig_shot_la,
            "sig_sys_LA": sig_sys_la,
            "sig_tot_LA": sig_tot_la,
            "SNR_LA": snr_la,
            "Q2_set": s_nom[m]["exp_Q2"],
        }
        if include_c1 and c_nom is not None and c_hi is not None:
            d_q2 = c_nom[m]["exp_Q2"] - s_nom[m]["exp_Q2"]
            sig_shot_q2 = math.sqrt((c_nom[m]["var_Q2_per_shot"] + s_nom[m]["var_Q2_per_shot"]) / n_shots)
            sig_sys_q2 = math.sqrt(
                (s_hi[m]["exp_Q2"] - s_nom[m]["exp_Q2"]) ** 2
                + (c_hi[m]["exp_Q2"] - c_nom[m]["exp_Q2"]) ** 2
            )
            sig_tot_q2 = math.sqrt(sig_shot_q2 ** 2 + sig_sys_q2 ** 2)
            snr_q2 = abs(d_q2) / sig_tot_q2 if sig_tot_q2 > 0.0 else float("inf")
            row.update({
                "Q2_c1": c_nom[m]["exp_Q2"],
                "Delta_Q2": d_q2,
                "sig_sys_Q2": sig_sys_q2,
                "sig_tot_Q2": sig_tot_q2,
                "SNR_Q2": snr_q2,
            })
        out[m] = row
    return out


# ---------------------------------------------------------------------------
# Baseline Platform Templates & Realistic Hardware Parameters
# ---------------------------------------------------------------------------

def h2_1_depol() -> NoiseProfile:
    return NoiseProfile(
        name="Quantinuum H2-1 (Depol Only / C0)",
        native_ms=True,
        p1q=1.0e-4,
        p2q=1.5e-3,
        p_mcmr=3.0e-3,
    )


def heron_depol() -> NoiseProfile:
    return NoiseProfile(
        name="IBM Heron (Depol Only / C0)",
        native_ms=False,
        p1q=3.0e-4,
        p2q=5.0e-3,
        p_mcmr=1.5e-2,
    )


def heron_zz_angles(nu_zz_hz: float, t_2q: float = 68e-9, t_mcmr: float = 1.2e-6) -> tuple[float, float]:
    """Convert static ZZ frequency nu_ZZ (Hz) to R_ZZ angles: theta = 2*pi*nu_ZZ*t (conservative)."""
    return 2.0 * math.pi * nu_zz_hz * t_2q, 2.0 * math.pi * nu_zz_hz * t_mcmr


# ---------------------------------------------------------------------------
# Breakdown Threshold Bisection Solvers (Gate 0D: min_{M=1..3} SNR_LA >= 2.0)
# ---------------------------------------------------------------------------

def bisect_threshold(
    eval_min_snr_fn,
    lo_pass: float,
    hi_fail: float,
    target_snr: float = 2.0,
    iters: int = 16,
) -> float | None:
    if eval_min_snr_fn(lo_pass) < target_snr:
        return None
    if eval_min_snr_fn(hi_fail) >= target_snr:
        return hi_fail
    lo, hi = lo_pass, hi_fail
    for _ in range(iters):
        mid = 0.5 * (lo + hi)
        if eval_min_snr_fn(mid) >= target_snr:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


# ---------------------------------------------------------------------------
# Main Stress Test Runner
# ---------------------------------------------------------------------------

def print_la_table(title: str, res: dict[int, dict], show_q2: bool = False) -> None:
    print(f"\n--- {title} ---")
    if show_q2:
        print(
            f"  {'M':>2} | {'<Q2>_Set':>8} {'Delta_Q2':>8} {'SNR_Q2':>7} | "
            f"{'L(k=0)':>7} {'L(k>0)':>7} {'P(k=0)':>7} {'Delta_LA':>8} {'sig_tot':>8} {'SNR_LA':>7} {'Gate0D':>7}"
        )
        for m, r in res.items():
            g = "PASS" if r["SNR_LA"] >= 2.0 else "FAIL"
            print(
                f"  {m:2d} | {r['Q2_set']:8.5f} {r['Delta_Q2']:8.5f} {r['SNR_Q2']:7.2f} | "
                f"{r['L_set_zero']:7.4f} {r['L_set_nonzero']:7.4f} {r['P_all_zero']:7.4f} "
                f"{r['Delta_LA']:8.4f} {r['sig_tot_LA']:8.4f} {r['SNR_LA']:7.2f} {g:>7}"
            )
    else:
        print(
            f"  {'M':>2} | {'<Q2>_Set':>8} | "
            f"{'L(k=0)':>7} {'L(k>0)':>7} {'P(k=0)':>7} {'Delta_LA':>8} {'sig_tot':>8} {'SNR_LA':>7} {'Gate0D':>7}"
        )
        for m, r in res.items():
            g = "PASS" if r["SNR_LA"] >= 2.0 else "FAIL"
            print(
                f"  {m:2d} | {r['Q2_set']:8.5f} | "
                f"{r['L_set_zero']:7.4f} {r['L_set_nonzero']:7.4f} {r['P_all_zero']:7.4f} "
                f"{r['Delta_LA']:8.4f} {r['sig_tot_LA']:8.4f} {r['SNR_LA']:7.2f} {g:>7}"
            )


def main() -> None:
    parser = argparse.ArgumentParser(description="P2-2A 7-Qubit QPU Realistic Noise Stress Test")
    parser.add_argument("--shots", type=int, default=4096, help="Shots per circuit (default: 4096)")
    args = parser.parse_args()
    N_SHOTS = args.shots
    t0 = time.perf_counter()

    print("=" * 96)
    print("P2-2A: 7-QUBIT SETSPACE EXACT DENSITY-MATRIX REALISTIC NOISE STRESS TEST")
    print("Attribution (Hard Rule #0): inspired_by='@WhatMatMeans' | Local 7q (dim=128) | frontier_calls=0")
    print("=" * 96)

    # -----------------------------------------------------------------------
    # 1. Positive Control C0 (Exact Reproduction of W2A Depolarizing Baseline)
    # -----------------------------------------------------------------------
    print("\n[1] POSITIVE CONTROL C0: W2A DEPOLARIZING-ONLY REPRODUCTION (N_shots = 4096)")
    c0_h2 = compute_snr_metrics(h2_1_depol(), n_shots=N_SHOTS, max_M=4, include_c1=True)
    c0_ib = compute_snr_metrics(heron_depol(), n_shots=N_SHOTS, max_M=4, include_c1=True)
    print_la_table("Quantinuum H2-1 (C0 Depol Only)", c0_h2, show_q2=True)
    print_la_table("IBM Heron (C0 Depol Only)", c0_ib, show_q2=True)

    # Assert exact C0 match to W2A reference values
    exp_h2_snr = {1: 87.39, 2: 51.06, 3: 37.75, 4: 27.34}
    exp_ib_snr = {1: 23.90, 2: 14.69, 3: 10.65, 4: 8.05}
    for m in range(1, 5):
        assert abs(c0_h2[m]["SNR_LA"] - exp_h2_snr[m]) < 0.03, f"H2-1 C0 mismatch M={m}: {c0_h2[m]['SNR_LA']}"
        assert abs(c0_ib[m]["SNR_LA"] - exp_ib_snr[m]) < 0.03, f"Heron C0 mismatch M={m}: {c0_ib[m]['SNR_LA']}"
    print("  [C0 PASS] Exact 7-qubit simulator matches W2A SNR_LA across M=1..4 (<0.03).")

    # -----------------------------------------------------------------------
    # 2. Axis (a): Coherent ZZ Crosstalk Sweep
    # -----------------------------------------------------------------------
    print("\n[2] AXIS (a): COHERENT ZZ CROSSTALK SWEEP (Active-Active & Active-Spectator + MCMR)")
    zz_sweep = [0.0, 0.01, 0.02, 0.05, 0.10]

    for label, base in [("Quantinuum H2-1", h2_1_depol()), ("IBM Heron", heron_depol())]:
        print(f"\n  --- {label}: Uniform Per-2Q & Per-MCMR theta_ZZ Sweep (M=1..3) ---")
        print(f"  {'theta_ZZ':>9} | {'M=1 SNR':>8} {'M=2 SNR':>8} {'M=3 SNR':>8} | {'M=1 dLA':>8} {'M=3 dLA':>8} {'M=3 <Q2>':>9} {'Gate0D(1..3)':>12}")
        for th in zz_sweep:
            p = NoiseProfile(
                name=label, native_ms=base.native_ms, p1q=base.p1q, p2q=base.p2q, p_mcmr=base.p_mcmr,
                theta_zz_2q=th, theta_zz_mcmr=th,
            )
            r = compute_snr_metrics(p, n_shots=N_SHOTS, max_M=3, include_c1=False)
            ok = all(r[m]["SNR_LA"] >= 2.0 for m in (1, 2, 3))
            print(
                f"  {th:9.3f} | {r[1]['SNR_LA']:8.2f} {r[2]['SNR_LA']:8.2f} {r[3]['SNR_LA']:8.2f} | "
                f"{r[1]['Delta_LA']:8.4f} {r[3]['Delta_LA']:8.4f} {r[3]['Q2_set']:9.5f} {'PASS' if ok else 'FAIL':>12}"
            )

    print("\n  --- Realistic Hardware ZZ Values ---")
    print(f"  {'Config':<48} | {'th_2Q':>7} {'th_MCMR':>8} | {'M=1':>6} {'M=2':>6} {'M=3':>6} {'Gate0D':>7}")
    real_zz_cases = [
        ("H2-1 realistic (1e-4 rad)", h2_1_depol(), 1e-4, 1e-4),
        ("H2-1 realistic (1e-3 rad)", h2_1_depol(), 1e-3, 1e-3),
        ("Heron tunable coupler (2 kHz: 68ns+1.2us)", heron_depol(), *heron_zz_angles(2e3)),
        ("Heron tunable coupler (10 kHz: 68ns+1.2us)", heron_depol(), *heron_zz_angles(10e3)),
        ("Heron tunable coupler (20 kHz: 68ns+1.2us)", heron_depol(), *heron_zz_angles(20e3)),
    ]
    for cname, base, th2, thm in real_zz_cases:
        p = NoiseProfile(
            name=cname, native_ms=base.native_ms, p1q=base.p1q, p2q=base.p2q, p_mcmr=base.p_mcmr,
            theta_zz_2q=th2, theta_zz_mcmr=thm,
        )
        r = compute_snr_metrics(p, n_shots=N_SHOTS, max_M=3, include_c1=False)
        ok = all(r[m]["SNR_LA"] >= 2.0 for m in (1, 2, 3))
        print(
            f"  {cname:<48} | {th2:7.4f} {thm:8.4f} | "
            f"{r[1]['SNR_LA']:6.2f} {r[2]['SNR_LA']:6.2f} {r[3]['SNR_LA']:6.2f} {'PASS' if ok else 'FAIL':>7}"
        )

    # -----------------------------------------------------------------------
    # 3. Axis (b): Systematic Over-Rotation Sweep
    # -----------------------------------------------------------------------
    print("\n[3] AXIS (b): SYSTEMATIC OVER-ROTATION SWEEP eps_rot in {0, +-1%, +-2%, +-3%, +-5%}")
    eps_sweep = [0.0, 0.01, -0.01, 0.02, -0.02, 0.03, -0.03, 0.05, -0.05]
    for label, base in [("Quantinuum H2-1", h2_1_depol()), ("IBM Heron", heron_depol())]:
        print(f"\n  --- {label}: eps_1Q = eps_2Q = eps_rot (M=1..3) ---")
        print(f"  {'eps_rot':>8} | {'M=1 SNR':>8} {'M=2 SNR':>8} {'M=3 SNR':>8} | {'M=1 dLA':>8} {'M=3 dLA':>8} {'M=3 <Q2>':>9} {'Gate0D(1..3)':>12}")
        for eps in eps_sweep:
            p = NoiseProfile(
                name=label, native_ms=base.native_ms, p1q=base.p1q, p2q=base.p2q, p_mcmr=base.p_mcmr,
                eps_1q=eps, eps_2q=eps,
            )
            r = compute_snr_metrics(p, n_shots=N_SHOTS, max_M=3, include_c1=False)
            ok = all(r[m]["SNR_LA"] >= 2.0 for m in (1, 2, 3))
            print(
                f"  {eps*100:+7.1f}% | {r[1]['SNR_LA']:8.2f} {r[2]['SNR_LA']:8.2f} {r[3]['SNR_LA']:8.2f} | "
                f"{r[1]['Delta_LA']:8.4f} {r[3]['Delta_LA']:8.4f} {r[3]['Q2_set']:9.5f} {'PASS' if ok else 'FAIL':>12}"
            )

    # -----------------------------------------------------------------------
    # 4. Axis (c): T1/T2 Amplitude + Phase Damping (2Q + MCMR Idle Windows)
    # -----------------------------------------------------------------------
    print("\n[4] AXIS (c): T1/T2 AMPLITUDE + PHASE DAMPING (2Q GATES + MCMR IDLE)")
    t1t2_cases = [
        ("H2-1 T1/T2 (T1=10s, T2=1s, 2Q=250us, MCMR=5ms)", h2_1_depol(), 10.0, 1.0, 250e-6, 5e-3),
        ("Heron T1/T2 (T1=200us, T2=150us, 2Q=68ns, MCMR=1.2us)", heron_depol(), 200e-6, 150e-6, 68e-9, 1.2e-6),
        ("Heron Degraded T1/T2 (T1=80us, T2=50us, MCMR=1.2us)", heron_depol(), 80e-6, 50e-6, 68e-9, 1.2e-6),
        ("Heron Slow MCMR (T1=200us, T2=150us, MCMR=3.0us)", heron_depol(), 200e-6, 150e-6, 68e-9, 3.0e-6),
    ]
    print(f"  {'Profile':<54} | {'M=1':>6} {'M=2':>6} {'M=3':>6} {'M=4':>6} {'Gate0D(1..3)':>12}")
    for cname, base, t1, t2, t2q, tm in t1t2_cases:
        p = NoiseProfile(
            name=cname, native_ms=base.native_ms, p1q=base.p1q, p2q=base.p2q, p_mcmr=base.p_mcmr,
            t1=t1, t2=t2, t_2q=t2q, t_mcmr=tm,
        )
        r = compute_snr_metrics(p, n_shots=N_SHOTS, max_M=4, include_c1=False)
        ok = all(r[m]["SNR_LA"] >= 2.0 for m in (1, 2, 3))
        print(
            f"  {cname:<54} | {r[1]['SNR_LA']:6.2f} {r[2]['SNR_LA']:6.2f} "
            f"{r[3]['SNR_LA']:6.2f} {r[4]['SNR_LA']:6.2f} {'PASS' if ok else 'FAIL':>12}"
        )

    # -----------------------------------------------------------------------
    # 5. Combined Realistic Profile (Depol + T1/T2 + ZZ + +-1% / +-2% Over-Rotation)
    # -----------------------------------------------------------------------
    print("\n[5] COMBINED REALISTIC HARDWARE PROFILES (M = 1..4, N_shots = 4096)")
    combined_defs = [
        ("Quantinuum H2-1 Combined (+1% rot, 5e-4 ZZ, T1/T2)", h2_1_depol(), 5e-4, 5e-4, +0.01, 10.0, 1.0, 250e-6, 5e-3),
        ("Quantinuum H2-1 Combined (-1% rot, 5e-4 ZZ, T1/T2)", h2_1_depol(), 5e-4, 5e-4, -0.01, 10.0, 1.0, 250e-6, 5e-3),
        ("Quantinuum H2-1 Combined (+2% rot, 1e-3 ZZ, T1/T2)", h2_1_depol(), 1e-3, 1e-3, +0.02, 10.0, 1.0, 250e-6, 5e-3),
        ("Quantinuum H2-1 Combined (-2% rot, 1e-3 ZZ, T1/T2)", h2_1_depol(), 1e-3, 1e-3, -0.02, 10.0, 1.0, 250e-6, 5e-3),
        ("IBM Heron Combined (+1% rot, 10kHz ZZ, T1/T2)", heron_depol(), *heron_zz_angles(10e3), +0.01, 200e-6, 150e-6, 68e-9, 1.2e-6),
        ("IBM Heron Combined (-1% rot, 10kHz ZZ, T1/T2)", heron_depol(), *heron_zz_angles(10e3), -0.01, 200e-6, 150e-6, 68e-9, 1.2e-6),
        ("IBM Heron Combined (+2% rot, 20kHz ZZ, T1/T2)", heron_depol(), *heron_zz_angles(20e3), +0.02, 200e-6, 150e-6, 68e-9, 1.2e-6),
        ("IBM Heron Combined (-2% rot, 20kHz ZZ, T1/T2)", heron_depol(), *heron_zz_angles(20e3), -0.02, 200e-6, 150e-6, 68e-9, 1.2e-6),
    ]
    for cname, base, th2, thm, eps, t1, t2, t2q, tm in combined_defs:
        p = NoiseProfile(
            name=cname, native_ms=base.native_ms, p1q=base.p1q, p2q=base.p2q, p_mcmr=base.p_mcmr,
            theta_zz_2q=th2, theta_zz_mcmr=thm, eps_1q=eps, eps_2q=eps,
            t1=t1, t2=t2, t_2q=t2q, t_mcmr=tm,
        )
        res = compute_snr_metrics(p, n_shots=N_SHOTS, max_M=4, include_c1=True)
        print_la_table(cname, res, show_q2=True)

    # -----------------------------------------------------------------------
    # 6. Dynamical Decoupling (Uniform XY4 vs Staggered Echo) Recovery Check on Heron
    # -----------------------------------------------------------------------
    print("\n[6] DYNAMICAL DECOUPLING (XY4 / STAGGERED ECHO) RECOVERY ON IBM HERON MCMR")
    print("  Tests DD recovery under severe MCMR ZZ crosstalk + static T2* dephasing + T1/T2:")
    dd_scenarios = [
        ("Heron 20kHz ZZ + 0.15 rad/cyc static Z", *heron_zz_angles(20e3), 0.15, 0.01),
        ("Heron Severe MCMR ZZ (theta_MCMR=0.35 rad) + 0.25 Z", heron_zz_angles(20e3)[0], 0.35, 0.25, 0.01),
        ("Heron Extreme MCMR ZZ (theta_MCMR=0.60 rad) + 0.40 Z", heron_zz_angles(20e3)[0], 0.60, 0.40, 0.02),
    ]
    base_ib = heron_depol()
    for sname, th2, thm, thz_s, eps in dd_scenarios:
        print(f"\n  Scenario: {sname}")
        print(f"  {'DD Mode':<16} | {'M=1 SNR':>8} {'M=2 SNR':>8} {'M=3 SNR':>8} | {'M=3 dLA':>8} {'Gate0D(1..3)':>12}")
        for dd_mode in ("none", "xy4_uniform", "xy4_staggered"):
            p = NoiseProfile(
                name=f"{sname} [{dd_mode}]", native_ms=False,
                p1q=base_ib.p1q, p2q=base_ib.p2q, p_mcmr=base_ib.p_mcmr,
                theta_zz_2q=th2, theta_zz_mcmr=thm, eps_1q=eps, eps_2q=eps,
                t1=200e-6, t2=150e-6, t_2q=68e-9, t_mcmr=1.2e-6,
                dd_mode=dd_mode, theta_z_static_mcmr=thz_s,
            )
            r = compute_snr_metrics(p, n_shots=N_SHOTS, max_M=3, include_c1=False)
            ok = all(r[m]["SNR_LA"] >= 2.0 for m in (1, 2, 3))
            print(
                f"  {dd_mode:<16} | {r[1]['SNR_LA']:8.2f} {r[2]['SNR_LA']:8.2f} {r[3]['SNR_LA']:8.2f} | "
                f"{r[3]['Delta_LA']:8.4f} {'PASS' if ok else 'FAIL':>12}"
            )

    # -----------------------------------------------------------------------
    # 7. Exact Breakdown Thresholds (Gate 0D: min_{M=1..3} SNR_LA >= 2.0)
    # -----------------------------------------------------------------------
    print("\n[7] EXACT GATE 0D BREAKDOWN THRESHOLDS (min_{M=1..3} SNR_LA = 2.0 at N_shots = 4096)")
    for label, base, t1_nom, t2_nom, t2q_nom, tm_nom in [
        ("Quantinuum H2-1", h2_1_depol(), 10.0, 1.0, 250e-6, 5e-3),
        ("IBM Heron", heron_depol(), 200e-6, 150e-6, 68e-9, 1.2e-6),
    ]:
        print(f"\n  --- {label} Breakdown Thresholds (on top of baseline depol/MCMR) ---")

        # (a1) Uniform theta_ZZ on both 2Q and MCMR
        def min_snr_zz_uniform(th: float) -> float:
            p = NoiseProfile(label, base.native_ms, base.p1q, base.p2q, base.p_mcmr, theta_zz_2q=th, theta_zz_mcmr=th)
            r = compute_snr_metrics(p, n_shots=N_SHOTS, max_M=3, include_c1=False)
            return min(r[m]["SNR_LA"] for m in (1, 2, 3))

        th_zz_max = bisect_threshold(min_snr_zz_uniform, 0.0, 0.25, iters=15)

        # (a2) MCMR-dominated ZZ (scaled with hardware 2Q/MCMR duration ratio)
        ratio_2q_mcmr = t2q_nom / tm_nom
        def min_snr_zz_mcmr(th_m: float) -> float:
            p = NoiseProfile(
                label, base.native_ms, base.p1q, base.p2q, base.p_mcmr,
                theta_zz_2q=th_m * ratio_2q_mcmr, theta_zz_mcmr=th_m,
            )
            r = compute_snr_metrics(p, n_shots=N_SHOTS, max_M=3, include_c1=False)
            return min(r[m]["SNR_LA"] for m in (1, 2, 3))

        th_zz_mcmr_max = bisect_threshold(min_snr_zz_mcmr, 0.0, 2.0, iters=15)
        nu_zz_max_khz = (th_zz_mcmr_max / (2.0 * math.pi * tm_nom * 1e3)) if th_zz_mcmr_max is not None else None

        # (b) Systematic over-rotation +eps and -eps
        def min_snr_eps(eps: float) -> float:
            p = NoiseProfile(label, base.native_ms, base.p1q, base.p2q, base.p_mcmr, eps_1q=eps, eps_2q=eps)
            r = compute_snr_metrics(p, n_shots=N_SHOTS, max_M=3, include_c1=False)
            return min(r[m]["SNR_LA"] for m in (1, 2, 3))

        eps_pos_max = bisect_threshold(min_snr_eps, 0.0, 0.50, iters=15)
        eps_neg_max = bisect_threshold(lambda e: min_snr_eps(-e), 0.0, 0.50, iters=15)

        # (c) Minimum T2 / t_MCMR ratio (holding T1/T2 fixed at hardware ratio, varying T2)
        t1_over_t2 = t1_nom / t2_nom
        def min_snr_t2_ratio(ratio_t2_mcmr: float) -> float:
            t2_val = ratio_t2_mcmr * tm_nom
            t1_val = t1_over_t2 * t2_val
            p = NoiseProfile(
                label, base.native_ms, base.p1q, base.p2q, base.p_mcmr,
                t1=t1_val, t2=t2_val, t_2q=t2q_nom, t_mcmr=tm_nom,
            )
            r = compute_snr_metrics(p, n_shots=N_SHOTS, max_M=3, include_c1=False)
            return min(r[m]["SNR_LA"] for m in (1, 2, 3))

        # Low ratio = worse T2 (fails); high ratio = better T2 (passes). Negate for bisect_threshold(lo_pass, hi_fail)
        # Use direct bisection on [0.2, 500.0]
        lo_fail, hi_pass = 0.2, 500.0
        for _ in range(16):
            mid = 0.5 * (lo_fail + hi_pass)
            if min_snr_t2_ratio(mid) >= 2.0:
                hi_pass = mid
            else:
                lo_fail = mid
        min_t2_ratio = 0.5 * (lo_fail + hi_pass)
        actual_ratio = t2_nom / tm_nom

        print(f"    max theta_ZZ (per-2Q & MCMR uniform) : {th_zz_max:.4f} rad")
        print(f"    max theta_ZZ_MCMR (hardware ratio)   : {th_zz_mcmr_max:.4f} rad  (~ {nu_zz_max_khz:.2f} kHz)")
        print(f"    max +eps_rot                         : +{eps_pos_max*100:.2f}%")
        print(f"    max -eps_rot                         : -{eps_neg_max*100:.2f}%")
        print(f"    min (T2 / t_MCMR)                    : {min_t2_ratio:.2f}  (actual = {actual_ratio:.1f}, headroom = {actual_ratio/min_t2_ratio:.1f}x)")

    print(f"\nTotal runtime: {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
