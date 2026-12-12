#!/usr/bin/env python3
"""
Phase 2, Track P2-1A — Non-Markovian Collision-Model Memory Tape in 1+1D Schwinger
===================================================================================
inspired_by: "@WhatMatMeans"
Explicit credit: @WhatMatMeans (originator of the Setspace framework).

Tests whether upgrading the Markovian Setspace channel E_{gamma, p} (killed in W1A
via unitality rho_inf -> I/D and gap-induced sqrt(p) Lamb-shift scaling alpha ~ -0.41)
to a k-step coherent Setspace ancilla memory tape (k in {0, 1, 2}) with intra-bath
partial-SWAP / Heisenberg / XXZ coupling U_env(eta) induces:
  1. Non-unital steady-state deviation or metastable freeze-in (rho_inf != I/D),
  2. Sign flip of the weak-p scaling exponent alpha > 0 (recovery of 1/sqrt(p)), or
  3. Genuine chiral charge lifetime / integral gain int |<Q_5(t)>| dt over k=0.

Models & Realizations (reusing exact CP-closed PBC N=6, D=98 Schwinger from W1A):
  - Realization 1 (Exact W1A Qutrit Stinespring Tape, d_A = 3):
    Exact 3-branch Stinespring unitary dilation U_SE of W1A's [K0, K1, K2] with
    S_+ = exp(0.4i Q_5) and intra-bath partial-SWAP U_PSWAP(eta) = cos(eta)I - i sin(eta)SWAP.
    At k=0 or eta=0, matches W1A Kraus evolution identically to < 1e-13.
  - Realization 2 (Qubit Setspace Memory Tape, d_A = 2):
    Strictly unital CP-covariant qubit collision unitary
      U_SE(p, gamma) = exp(-i sqrt(2p) [gamma * sin(0.4 Q_5) x sigma_z + cos(0.4 Q_5) x sigma_x])
    (commuting generators => strictly unital to < 1e-15; gamma=0 => strictly CP-even),
    tested with both Partial-SWAP / Isotropic Heisenberg (Delta=1) and XXZ (Delta in {0, 2}).

Mandatory Shared Controls:
  - C1: k=0 and eta=0 (reproduces W1A alpha ~ -0.41 and rho_inf -> I/D).
  - C2: gamma=0 (CP-symmetric unitary/dissipative baseline => max|Q_5| < 1e-12).
"""

from __future__ import annotations

import argparse
import math
import os
import time
from itertools import combinations

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import numpy as np
from scipy.linalg import expm


# ---------------------------------------------------------------------------
# 1. Exact CP-Closed PBC 1+1D Schwinger Model (reused verbatim from W1A)
# ---------------------------------------------------------------------------

def build_pbc_cp_schwinger(
    N: int = 6, m: float = 0.25, g: float = 1.0, a: float = 1.0, L0_cut: int = 2
) -> dict:
    """Exact CP-closed PBC Kogut-Susskind Schwinger sector at Q_tot=0 (D=98 for N=6)."""
    L0_vals = list(range(-L0_cut - 1, L0_cut + 1))
    fermion_basis = [
        sum(1 << i for i in ones) for ones in combinations(range(N), N // 2)
    ]
    f_idx = {s: i for i, s in enumerate(fermion_basis)}
    D_f = len(fermion_basis)
    D_raw = D_f * len(L0_vals)

    H_kin = np.zeros((D_raw, D_raw), dtype=float)
    H_mass = np.zeros((D_raw, D_raw), dtype=float)
    L_mat = np.zeros((D_raw, N), dtype=float)
    Q5 = np.zeros((D_raw, D_raw), dtype=complex)
    U_cp = np.zeros((D_raw, D_raw), dtype=float)
    signs_k = np.array([(-1.0) ** k for k in range(N)], dtype=float)

    for l_i, L0 in enumerate(L0_vals):
        for r, s in enumerate(fermion_basis):
            row = l_i * D_f + r
            sz = np.array([1.0 if ((s >> k) & 1) else -1.0 for k in range(N)])
            q = 0.5 * (sz + signs_k)
            H_mass[row, row] = m * float(np.sum(signs_k * 0.5 * (sz + 1.0)))
            L_mat[row] = L0 + np.cumsum(q)
            for j in range(N):
                jn = (j + 1) % N
                bj = (s >> j) & 1
                bjn = (s >> jn) & 1
                if bj != bjn:
                    s2 = s ^ (1 << j) ^ (1 << jn)
                    c = f_idx[s2]
                    if j < N - 1:
                        col = l_i * D_f + c
                        jw = 1.0
                    else:
                        dL0 = -1 if ((s >> (N - 1)) & 1) == 1 else 1
                        new_L0 = L0 + dL0
                        if new_L0 not in L0_vals:
                            continue
                        col = L0_vals.index(new_L0) * D_f + c
                        jw = -1.0 if ((N // 2) % 2 == 0) else 1.0
                    H_kin[row, col] += jw / (2.0 * a)
                    if bj == 0:
                        Q5[col, row] += 0.5j * jw
                        Q5[row, col] -= 0.5j * jw

            q0 = 1 if (s & 1) else 0
            new_L0_cp = -L0 - q0 - 1
            if new_L0_cp in L0_vals:
                s_c = s ^ ((1 << N) - 1)
                b0_c = s_c & 1
                s_new = (s_c >> 1) | (b0_c << (N - 1))
                sgn = (-1.0 if ((N // 2) % 2 == 0) else 1.0) if b0_c == 1 else 1.0
                U_cp[L0_vals.index(new_L0_cp) * D_f + f_idx[s_new], row] = sgn

    valid = np.array(
        [row for row in range(D_raw) if np.max(np.abs(L_mat[row] + 0.5)) <= L0_cut + 0.5 + 1e-9]
    )
    H_kin = H_kin[np.ix_(valid, valid)]
    H_mass = H_mass[np.ix_(valid, valid)]
    L_mat = L_mat[valid]
    Q5 = Q5[np.ix_(valid, valid)]
    U_cp = U_cp[np.ix_(valid, valid)]
    D = len(valid)

    th = np.pi / (2.0 * np.pi)
    el = 0.5 * (g ** 2) * a * np.sum((L_mat + th) ** 2, axis=1)
    H_pi = H_kin + H_mass + np.diag(el)
    E_pi = np.diag(np.mean(L_mat, axis=1) + th)

    evals, evecs = np.linalg.eigh(H_pi)
    psi0 = evecs[:, 0].astype(complex)
    psi1 = evecs[:, 1].astype(complex)

    assert np.max(np.abs(U_cp.T @ H_pi @ U_cp - H_pi)) < 1e-13
    assert np.max(np.abs(U_cp.T @ Q5 @ U_cp + Q5)) < 1e-13
    assert np.max(np.abs(U_cp.T @ E_pi @ U_cp + E_pi)) < 1e-13
    assert abs(float(np.real(psi0.conj() @ Q5 @ psi0))) < 1e-13
    assert abs(float(np.real(psi0.conj() @ E_pi @ psi0))) < 1e-12

    return {
        "N": N,
        "D": D,
        "H_pi": H_pi,
        "E_pi": E_pi,
        "Q5": Q5,
        "U_cp": U_cp,
        "psi0": psi0,
        "psi1": psi1,
        "gap_pi": float(evals[1] - evals[0]),
    }


# ---------------------------------------------------------------------------
# 2. Collision Unitaries (Qutrit Exact W1A Stinespring & Qubit Setspace)
# ---------------------------------------------------------------------------

def build_w1a_kraus(S_plus: np.ndarray, p: float, gamma: float) -> list[np.ndarray]:
    """Exact W1A 3-Kraus Setspace channel [K0, K1, K2]."""
    D = S_plus.shape[0]
    I_D = np.eye(D, dtype=complex)
    S_minus = S_plus.conj().T
    p0 = 1.0 - 2.0 * p
    c = gamma * math.sqrt(p0 / 2.0)
    K0 = math.sqrt(p0 * (1.0 - gamma ** 2)) * I_D
    K1 = math.sqrt(p) * S_plus + c * I_D
    K2 = math.sqrt(p) * S_minus - c * I_D
    return [K0, K1, K2]


def build_qutrit_stinespring_unitary(
    Q5: np.ndarray, p: float, gamma: float, phi: float = 0.4
) -> tuple[np.ndarray, list[np.ndarray]]:
    """Exact CP-covariant unitary U_SE on H_S x C^3 whose |0>_A block equals W1A's [K0, K1, K2].

    Constructed analytically in the Q5 eigenbasis so that at gamma=0,
    (U_CP x X_A) U_SE (U_CP^H x X_A) = U_SE identically (where X_A swaps |1> <-> |2>),
    preventing spurious CP-breaking from arbitrary orthogonal complement choices at k >= 1.
    """
    D = Q5.shape[0]
    d_A = 3
    S_plus = expm(1j * phi * Q5)
    Ks = build_w1a_kraus(S_plus, p=p, gamma=gamma)

    evals, evecs = np.linalg.eigh(Q5)
    p0 = 1.0 - 2.0 * p
    c = gamma * math.sqrt(p0 / 2.0)
    k0_val = math.sqrt(p0 * (1.0 - gamma ** 2))
    rt_p = math.sqrt(p)

    U_eig = np.zeros((D, d_A, D, d_A), dtype=complex)
    for idx, lam in enumerate(evals):
        k0 = complex(k0_val)
        k1 = rt_p * np.exp(1j * phi * lam) + c
        k2 = rt_p * np.exp(-1j * phi * lam) - c
        v = np.array([k0, k1, k2], dtype=complex)
        r_perp = math.sqrt(abs(k1) ** 2 + abs(k2) ** 2)
        if r_perp < 1e-14:
            e1 = np.array([0.0, 1.0, 0.0], dtype=complex)
            e2 = np.array([0.0, 0.0, 1.0], dtype=complex)
        else:
            e1 = np.array([0.0, -np.conj(k2), np.conj(k1)], dtype=complex) / r_perp
            e2 = np.array([-r_perp ** 2, k0 * k1, k0 * k2], dtype=complex) / r_perp
        w_plus = (e2 + e1) / math.sqrt(2.0)
        w_minus = (e2 - e1) / math.sqrt(2.0)
        u3 = np.column_stack([v, w_plus, w_minus])
        U_eig[idx, :, idx, :] = u3

    I3 = np.eye(d_A, dtype=complex)
    W = np.kron(evecs, I3)
    U = W @ U_eig.reshape(D * d_A, D * d_A) @ W.conj().T

    # Verify exact unitarity and exact match to W1A [K0, K1, K2]
    u_err = float(np.max(np.abs(U.conj().T @ U - np.eye(D * d_A))))
    U_ten = U.reshape(D, d_A, D, d_A)
    k_err = max(float(np.max(np.abs(U_ten[:, a_idx, :, 0] - Ks[a_idx]))) for a_idx in range(3))
    assert u_err < 1e-12 and k_err < 1e-12, f"u_err={u_err}, k_err={k_err}"
    return U, Ks


def build_qubit_setspace_unitary(
    Q5: np.ndarray, p: float, gamma: float, phi: float = 0.4
) -> tuple[np.ndarray, list[np.ndarray]]:
    """Strictly unital, CP-covariant qubit collision unitary on H_S x C^2.

    U_SE = exp(-i * sqrt(2*p) * [gamma * sin(phi*Q5) x sigma_z + cos(phi*Q5) x sigma_x])
    Because [sin(phi*Q5), cos(phi*Q5)] = 0, K0 and K1 are normal commuting functions
    of Q5 alone => strictly CPTP and strictly unital (< 1e-14) for all (p, gamma),
    strictly CP-even at gamma=0, and reproduces O(p) dissipation + O(sqrt(p)) Lamb shift.
    """
    D = Q5.shape[0]
    evals, evecs = np.linalg.eigh(Q5)
    s_eig = np.sin(phi * evals)
    c_eig = np.cos(phi * evals)
    scale = math.sqrt(2.0 * p)

    # Analytical 2x2 unitary per Q5 eigenvalue lambda:
    # exp(-i * (alpha * sigma_z + beta * sigma_x))
    sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
    sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
    I2 = np.eye(2, dtype=complex)

    U_eig = np.zeros((D, 2, D, 2), dtype=complex)
    for idx in range(D):
        a = scale * gamma * s_eig[idx]
        b = scale * c_eig[idx]
        r = math.hypot(a, b)
        if r < 1e-15:
            u2 = I2
        else:
            u2 = math.cos(r) * I2 - 1j * (math.sin(r) / r) * (a * sz + b * sx)
        U_eig[idx, :, idx, :] = u2

    # Rotate from Q5 eigenbasis back to computational Schwinger basis
    U_eig_mat = U_eig.reshape(D * 2, D * 2)
    W = np.kron(evecs, I2)
    U = W @ U_eig_mat @ W.conj().T

    # Extract K0, K1 for audit
    U_ten = U.reshape(D, 2, D, 2)
    K0 = U_ten[:, 0, :, 0]
    K1 = U_ten[:, 1, :, 0]
    I_D = np.eye(D, dtype=complex)
    cptp_err = float(np.max(np.abs(K0.conj().T @ K0 + K1.conj().T @ K1 - I_D)))
    unital_err = float(np.max(np.abs(K0 @ K0.conj().T + K1 @ K1.conj().T - I_D)))
    assert cptp_err < 1e-13 and unital_err < 1e-13, f"cptp={cptp_err}, unital={unital_err}"
    return U, [K0, K1]


def build_intra_bath_unitary(
    d_A: int, kind: str, eta: float, delta: float = 1.0
) -> np.ndarray:
    """Build 2-ancilla intra-bath unitary U_env(eta) of shape (d_A^2, d_A^2).

    kind:
      - 'pswap': cos(eta) I - i sin(eta) SWAP (works for d_A = 2 or 3).
      - 'xxz':   exp(-i * eta * (X x X + Y x Y + delta * Z x Z)) (for d_A = 2).
                 Note: at delta=1.0, XXZ equals exp(i*eta) * (cos(2*eta)I - i*sin(2*eta)SWAP).
    """
    swap = np.zeros((d_A * d_A, d_A * d_A), dtype=complex)
    for i in range(d_A):
        for j in range(d_A):
            swap[i * d_A + j, j * d_A + i] = 1.0
    if kind == "pswap":
        return math.cos(eta) * np.eye(d_A * d_A, dtype=complex) - 1j * math.sin(eta) * swap
    elif kind == "xxz":
        assert d_A == 2, "XXZ defined for qubit ancillas d_A=2"
        sx = np.array([[0.0, 1.0], [1.0, 0.0]], dtype=complex)
        sy = np.array([[0.0, -1.0j], [1.0j, 0.0]], dtype=complex)
        sz = np.array([[1.0, 0.0], [0.0, -1.0]], dtype=complex)
        H_xxz = np.kron(sx, sx) + np.kron(sy, sy) + delta * np.kron(sz, sz)
        return expm(-1j * eta * H_xxz)
    else:
        raise ValueError(f"Unknown intra-bath interaction kind: {kind}")


# ---------------------------------------------------------------------------
# 3. Tensor-Contraction Non-Markovian Collision-Model Propagator
# ---------------------------------------------------------------------------

def step_memory_tape(
    rho_sm: np.ndarray,
    U_S: np.ndarray,
    U_SE: np.ndarray,
    U_env: np.ndarray,
    D: int,
    d_A: int,
    k: int,
) -> np.ndarray:
    """Advance joint state rho_{S, M_1..M_k} by one collision step (zero full-tape allocation).

    Protocol (Ciccarello-Giovannetti-Palma non-Markovian PSWAP/XXZ tape):
      1. Evolve S by U_S = exp(-i dt H_pi).
      2. Cascade U_env along (M_{k-1}, M_k) -> ... -> (M_1, M_2), tracing out M_k
         (which commutes with U_env(A_0, M_1)), then apply U_env on (A_0=|0><0|, M_1)
         and trace M_1 when k=1.
      3. Collide (S, A_0) via U_SE; A_0 becomes new M_1.
    At k=0 or eta=0, reduces identically to Markovian channel Tr_A[U_SE (U_S rho U_S^H x |0><0|) U_SE^H].
    """
    M = d_A ** k
    U_Sd = U_S.conj().T
    U_SEd = U_SE.conj().T

    # 1. Evolve S by U_S
    r = rho_sm.reshape(D, M, D, M)
    r = (U_S @ r.reshape(D, M * D * M)).reshape(D, M, D, M)
    r = r.transpose(0, 1, 3, 2).reshape(D * M * M, D)
    r = (r @ U_Sd).reshape(D, M, M, D).transpose(0, 1, 3, 2).reshape(D * M, D * M)

    if k == 0:
        rho_ext = np.zeros((D, d_A, D, d_A), dtype=complex)
        rho_ext[:, 0, :, 0] = r
        rho_ext = (U_SE @ rho_ext.reshape(D * d_A, D * d_A)) @ U_SEd
        return np.trace(rho_ext.reshape(D, d_A, D, d_A), axis1=1, axis2=3)

    if k == 1:
        # Exact Kraus form of Tr_{M_1}[U_env(A_0, M_1) (|0><0| x rho_{S, M_1}) U_env^H]:
        # E_b[a, j] = U_env[(0? no: a, b), (0, j)], acting on M_1 -> A_0
        U4 = U_env.reshape(d_A, d_A, d_A, d_A)
        r_sm = r.reshape(D, d_A, D, d_A)
        r_sa = np.zeros_like(r_sm)
        for b in range(d_A):
            Eb = U4[:, b, 0, :]  # (d_A, d_A)
            # Apply Eb on ket axis 1 and Eb^* on bra axis 3
            tmp = np.einsum("ai,sitr->satr", Eb, r_sm)
            r_sa += np.einsum("satr,jr->satj", tmp, Eb.conj())
        r_mat = r_sa.reshape(D * d_A, D * d_A)
        return (U_SE @ r_mat) @ U_SEd

    # k >= 2: apply U_env on (M_{k-1}, M_k) -> ... -> (M_1, M_2), trace M_k,
    # then append A_0=|0><0|, apply U_env(A_0, M_1), and collide (S, A_0).
    r_ten = r.reshape((D,) + (d_A,) * k + (D,) + (d_A,) * k)
    if not np.allclose(U_env, np.eye(d_A * d_A), atol=1e-14):
        U_env_d = U_env.conj().T
        n_ket = k + 1
        n_total = 2 * n_ket
        for m in range(k - 1, 0, -1):
            k_axes = (m, m + 1)
            other_k = [ax for ax in range(n_total) if ax not in k_axes]
            perm_k = list(k_axes) + other_k
            rho_p = (U_env @ r_ten.transpose(perm_k).reshape(d_A * d_A, -1)).reshape(
                [d_A, d_A] + [r_ten.shape[ax] for ax in other_k]
            )
            r_ten = rho_p.transpose(np.argsort(perm_k))

            b_axes = (n_ket + m, n_ket + m + 1)
            other_b = [ax for ax in range(n_total) if ax not in b_axes]
            perm_b = other_b + list(b_axes)
            rho_p = (r_ten.transpose(perm_b).reshape(-1, d_A * d_A) @ U_env_d).reshape(
                [r_ten.shape[ax] for ax in other_b] + [d_A, d_A]
            )
            r_ten = rho_p.transpose(np.argsort(perm_b))

    # Trace out M_k (ket axis k, bra axis 2k+1) BEFORE inserting A_0
    r_red = np.trace(r_ten, axis1=k, axis2=2 * k + 1)
    # Now shape is (D, M_1..M_{k-1}, D, M_1'..M_{k-1}'). Append A_0 = |0><0| at axis 1 and k+1.
    r_ext = np.zeros((D, d_A) + (d_A,) * (k - 1) + (D, d_A) + (d_A,) * (k - 1), dtype=complex)
    sl_km1 = (slice(None),) * (k - 1)
    r_ext[(slice(None), 0) + sl_km1 + (slice(None), 0) + sl_km1] = r_red

    if not np.allclose(U_env, np.eye(d_A * d_A), atol=1e-14):
        U_env_d = U_env.conj().T
        n_ket = k + 1
        n_total = 2 * n_ket
        k_axes = (1, 2)
        other_k = [ax for ax in range(n_total) if ax not in k_axes]
        perm_k = list(k_axes) + other_k
        rho_p = (U_env @ r_ext.transpose(perm_k).reshape(d_A * d_A, -1)).reshape(
            [d_A, d_A] + [r_ext.shape[ax] for ax in other_k]
        )
        r_ext = rho_p.transpose(np.argsort(perm_k))

        b_axes = (n_ket + 1, n_ket + 2)
        other_b = [ax for ax in range(n_total) if ax not in b_axes]
        perm_b = other_b + list(b_axes)
        rho_p = (r_ext.transpose(perm_b).reshape(-1, d_A * d_A) @ U_env_d).reshape(
            [r_ext.shape[ax] for ax in other_b] + [d_A, d_A]
        )
        r_ext = rho_p.transpose(np.argsort(perm_b))

    M_rest = d_A ** (k - 1)
    r4 = r_ext.reshape(D * d_A, M_rest, D * d_A, M_rest)
    r4 = (U_SE @ r4.reshape(D * d_A, -1)).reshape(D * d_A, M_rest, D * d_A, M_rest)
    r4 = r4.transpose(0, 1, 3, 2).reshape(D * d_A * M_rest * M_rest, D * d_A)
    r4 = (r4 @ U_SEd).reshape(D * d_A, M_rest, M_rest, D * d_A).transpose(0, 1, 3, 2)
    return r4.reshape(D * M, D * M)


def reduce_system(rho_sm: np.ndarray, D: int, d_A: int, k: int) -> np.ndarray:
    """Partial trace over memory register M_1..M_k."""
    if k == 0:
        return rho_sm
    M = d_A ** k
    return np.trace(rho_sm.reshape(D, M, D, M), axis1=1, axis2=3)


def init_joint_state(rho_S0: np.ndarray, D: int, d_A: int, k: int) -> np.ndarray:
    """Initialize rho_S0 x |0..0><0..0|."""
    if k == 0:
        return rho_S0.copy()
    M = d_A ** k
    out = np.zeros((D, M, D, M), dtype=complex)
    out[:, 0, :, 0] = rho_S0
    return out.reshape(D * M, D * M)


# ---------------------------------------------------------------------------
# 4. Observables, Power-Law Fit, & BLP Non-Markovianity Witness
# ---------------------------------------------------------------------------

def trace_distance(rho1: np.ndarray, rho2: np.ndarray) -> float:
    """0.5 * ||rho1 - rho2||_1 for Hermitian matrices."""
    diff = rho1 - rho2
    diff = 0.5 * (diff + diff.conj().T)
    evals = np.linalg.eigvalsh(diff)
    return float(0.5 * np.sum(np.abs(evals)))


def fit_power_law(ps: np.ndarray, ys: np.ndarray) -> tuple[float, float]:
    """Fit |y| = A * p^{-alpha} (W1A convention: alpha < 0 => |y| ~ p^{|alpha|})."""
    mask = np.abs(ys) > 1e-12
    if np.sum(mask) < 2:
        return float("nan"), float("nan")
    x = np.log(ps[mask])
    ly = np.log(np.abs(ys[mask]))
    slope, intercept = np.polyfit(x, ly, 1)
    ss_tot = float(np.sum((ly - np.mean(ly)) ** 2))
    y_pred = slope * x + intercept
    r2 = 1.0 - float(np.sum((ly - y_pred) ** 2)) / ss_tot if ss_tot > 0 else 1.0
    return float(-slope), r2


def run_trajectory(
    mod: dict,
    U_S: np.ndarray,
    U_SE: np.ndarray,
    U_env: np.ndarray,
    d_A: int,
    k: int,
    n_steps: int,
    dt: float,
    compute_blp: bool = False,
) -> dict:
    """Evolve from |psi0> (and |psi1> if compute_blp) and record all Phase 2 metrics."""
    D = mod["D"]
    Q5 = mod["Q5"]
    E_pi = mod["E_pi"]
    I_over_D = np.eye(D, dtype=complex) / D

    rho_sm = init_joint_state(np.outer(mod["psi0"], mod["psi0"].conj()), D, d_A, k)
    rho_sm_alt = (
        init_joint_state(np.outer(mod["psi1"], mod["psi1"].conj()), D, d_A, k)
        if compute_blp
        else None
    )

    peak_Q5 = 0.0
    peak_E = 0.0
    int_Q5 = 0.0
    int_E = 0.0
    blp_backflow = 0.0
    max_step_backflow = 0.0
    prev_td = 1.0 if compute_blp else 0.0
    Q5_T = Q5.T
    E_pi_T = E_pi.T
    blp_stride = 5

    for step in range(n_steps):
        rho_sm = step_memory_tape(rho_sm, U_S, U_SE, U_env, D, d_A, k)
        rho_S = reduce_system(rho_sm, D, d_A, k)
        qv = float(np.real(np.sum(Q5_T * rho_S)))
        ev = float(np.real(np.sum(E_pi_T * rho_S)))
        int_Q5 += abs(qv) * dt
        int_E += abs(ev) * dt
        if abs(qv) > abs(peak_Q5):
            peak_Q5 = qv
        if abs(ev) > abs(peak_E):
            peak_E = ev

        if compute_blp and rho_sm_alt is not None:
            rho_sm_alt = step_memory_tape(rho_sm_alt, U_S, U_SE, U_env, D, d_A, k)
            if (step + 1) % blp_stride == 0 or step == n_steps - 1:
                rho_S_alt = reduce_system(rho_sm_alt, D, d_A, k)
                td = trace_distance(rho_S, rho_S_alt)
                delta = td - prev_td
                if delta > 1e-12:
                    blp_backflow += delta
                    if delta > max_step_backflow:
                        max_step_backflow = delta
                prev_td = td

    rho_S_end = reduce_system(rho_sm, D, d_A, k)
    purity = float(np.real(np.trace(rho_S_end @ rho_S_end)))
    td_id = trace_distance(rho_S_end, I_over_D)
    q5_end = float(np.real(np.trace(Q5 @ rho_S_end)))
    e_end = float(np.real(np.trace(E_pi @ rho_S_end)))
    eff_tau_q5 = int_Q5 / abs(peak_Q5) if abs(peak_Q5) > 1e-12 else 0.0

    return {
        "peak_Q5": abs(peak_Q5),
        "signed_peak_Q5": peak_Q5,
        "end_Q5": q5_end,
        "peak_E": abs(peak_E),
        "end_E": e_end,
        "int_Q5": int_Q5,
        "int_E": int_E,
        "eff_tau_Q5": eff_tau_q5,
        "purity": purity,
        "td_to_I_D": td_id,
        "blp": blp_backflow,
        "max_blp_step": max_step_backflow,
        "rho_S_end": rho_S_end,
    }


# ---------------------------------------------------------------------------
# 5. Shared Controls (C1, C2) & Sweeps
# ---------------------------------------------------------------------------

def run_controls(mod: dict, U_S: np.ndarray, S_plus: np.ndarray, dt: float) -> None:
    print("=" * 96)
    print("1. MANDATORY SHARED CONTROLS C1 (k=0 / eta=0 reproduces W1A) & C2 (gamma=0 CP-conserving)")
    print("=" * 96)
    D = mod["D"]
    rho0 = np.outer(mod["psi0"], mod["psi0"].conj())

    # Verify exact match between W1A apply_kraus, k=0 qutrit, k=1(eta=0) qutrit, k=2(eta=0) qutrit
    p_test = 0.1
    U_se_q3, Ks_w1a = build_qutrit_stinespring_unitary(mod["Q5"], p=p_test, gamma=1.0)
    U_env_0_q3 = build_intra_bath_unitary(3, "pswap", 0.0)

    # 50 steps direct W1A Kraus vs k=0,1,2 at eta=0
    rho_w1a = rho0.copy()
    for _ in range(50):
        r = U_S @ rho_w1a @ U_S.conj().T
        rho_w1a = sum(K @ r @ K.conj().T for K in Ks_w1a)

    for k in [0, 1, 2]:
        res = run_trajectory(mod, U_S, U_se_q3, U_env_0_q3, d_A=3, k=k, n_steps=50, dt=dt)
        err = float(np.max(np.abs(res["rho_S_end"] - rho_w1a)))
        print(f"  C1 Qutrit Stinespring k={k}, eta=0 vs W1A Kraus (50 steps): max|drho|={err:.2e}")
        assert err < 1e-12

    # Qubit realization C1 match between k=0 and k=1,2 at eta=0
    U_se_q2, Ks_q2 = build_qubit_setspace_unitary(mod["Q5"], p=p_test, gamma=1.0)
    U_env_0_q2 = build_intra_bath_unitary(2, "pswap", 0.0)
    rho_q2_ref = rho0.copy()
    for _ in range(50):
        r = U_S @ rho_q2_ref @ U_S.conj().T
        rho_q2_ref = sum(K @ r @ K.conj().T for K in Ks_q2)
    for k in [0, 1, 2]:
        res = run_trajectory(mod, U_S, U_se_q2, U_env_0_q2, d_A=2, k=k, n_steps=50, dt=dt)
        err = float(np.max(np.abs(res["rho_S_end"] - rho_q2_ref)))
        print(f"  C1 Qubit Setspace     k={k}, eta=0 vs Kraus    (50 steps): max|drho|={err:.2e}")
        assert err < 1e-12

    # C2: gamma=0 across k in {0, 1, 2} and strong eta=0.8 (and XXZ Delta=0.5)
    for label, d_A, kind, delta, eta in [
        ("Qutrit PSWAP (eta=0.8)", 3, "pswap", 1.0, 0.8),
        ("Qubit PSWAP  (eta=0.8)", 2, "pswap", 1.0, 0.8),
        ("Qubit XXZ    (eta=0.8, D=0.5)", 2, "xxz", 0.5, 0.8),
    ]:
        if d_A == 3:
            U_se_c2, _ = build_qutrit_stinespring_unitary(mod["Q5"], p=0.1, gamma=0.0)
        else:
            U_se_c2, _ = build_qubit_setspace_unitary(mod["Q5"], p=0.1, gamma=0.0)
        U_env_c2 = build_intra_bath_unitary(d_A, kind, eta, delta=delta)
        for k in [0, 1, 2]:
            res = run_trajectory(mod, U_S, U_se_c2, U_env_c2, d_A=d_A, k=k, n_steps=100, dt=dt)
            print(
                f"  C2 (gamma=0) {label:30s} k={k}: peak|Q5|={res['peak_Q5']:.2e}, peak|E|={res['peak_E']:.2e}"
            )
            assert res["peak_Q5"] < 1e-12 and res["peak_E"] < 1e-12


def run_sweep_block(
    title: str,
    mod: dict,
    U_S: np.ndarray,
    S_plus: np.ndarray,
    d_A: int,
    env_kind: str,
    delta: float,
    etas: list[float],
    ks: list[int],
    p_grid: list[float],
    n_steps: int,
    dt: float,
) -> list[dict]:
    print("\n" + "=" * 96)
    print(f"SWEEP: {title}")
    print("=" * 96)
    rows = []
    # Precompute U_SE per p
    u_se_map = {}
    for p in p_grid:
        if d_A == 3:
            u_se_map[p], _ = build_qutrit_stinespring_unitary(mod["Q5"], p=p, gamma=1.0)
        else:
            u_se_map[p], _ = build_qubit_setspace_unitary(mod["Q5"], p=p, gamma=1.0)

    blp_ps = {0.2, 0.05, 0.01}
    # First run k=0 baseline across p_grid
    U_env_0 = build_intra_bath_unitary(d_A, env_kind, 0.0, delta=delta)
    base_by_p = {}
    for p in p_grid:
        base_by_p[p] = run_trajectory(
            mod, U_S, u_se_map[p], U_env_0, d_A=d_A, k=0, n_steps=n_steps, dt=dt, compute_blp=(p in blp_ps)
        )

    def summarize_config(k: int, eta: float, res_by_p: dict[float, dict]) -> dict:
        p_arr = np.array(p_grid)
        q_peaks = np.array([res_by_p[p]["peak_Q5"] for p in p_grid])
        e_peaks = np.array([res_by_p[p]["peak_E"] for p in p_grid])
        aQ_all, r2Q_all = fit_power_law(p_arr, q_peaks)
        p_weak = np.array([p for p in p_grid if p <= 0.05])
        q_weak = np.array([res_by_p[p]["peak_Q5"] for p in p_grid if p <= 0.05])
        e_weak = np.array([res_by_p[p]["peak_E"] for p in p_grid if p <= 0.05])
        aQ_w, r2Q_w = fit_power_law(p_weak, q_weak)
        aE_w, r2E_w = fit_power_law(p_weak, e_weak)

        ref_p = 0.05 if 0.05 in res_by_p else p_grid[0]
        gain_int = res_by_p[ref_p]["int_Q5"] / base_by_p[ref_p]["int_Q5"]
        gain_pk = res_by_p[ref_p]["peak_Q5"] / base_by_p[ref_p]["peak_Q5"]
        gain_int_002 = res_by_p[0.002]["int_Q5"] / base_by_p[0.002]["int_Q5"]
        max_blp = max(res_by_p[p]["blp"] for p in p_grid)
        r02 = res_by_p[0.2]
        return {
            "k": k,
            "eta": eta,
            "aQ_weak": aQ_w,
            "r2Q_weak": r2Q_w,
            "aQ_all": aQ_all,
            "aE_weak": aE_w,
            "r2E_weak": r2E_w,
            "pkQ_05": res_by_p[ref_p]["peak_Q5"],
            "intQ_05": res_by_p[ref_p]["int_Q5"],
            "gain_int_05": gain_int,
            "gain_pk_05": gain_pk,
            "gain_int_002": gain_int_002,
            "pur_02": r02["purity"],
            "tdID_02": r02["td_to_I_D"],
            "q5end_02": r02["end_Q5"],
            "blp_05": res_by_p[ref_p]["blp"],
            "max_blp": max_blp,
            "res_by_p": res_by_p,
        }

    print(
        f"  {'k':>2} {'eta':>6} | {'aQ(weak)':>8} {'R2':>6} {'aE(weak)':>8} | "
        f"{'pkQ5@.05':>8} {'intQ@.05':>8} {'I/I0@.05':>8} {'I/I0@.002':>9} | "
        f"{'pur@.2':>7} {'D(I/D)@.2':>9} {'BLP_max':>8}",
        flush=True,
    )
    print("  " + "-" * 108, flush=True)

    r0 = summarize_config(0, 0.0, base_by_p)
    rows.append(r0)
    print(
        f"  {r0['k']:2d} {r0['eta']:6.3f} | {r0['aQ_weak']:+8.3f} {r0['r2Q_weak']:6.3f} {r0['aE_weak']:+8.3f} | "
        f"{r0['pkQ_05']:8.4f} {r0['intQ_05']:8.2f} {r0['gain_int_05']:8.3f} {r0['gain_int_002']:9.3f} | "
        f"{r0['pur_02']:7.4f} {r0['tdID_02']:9.4f} {r0['max_blp']:8.4f}",
        flush=True,
    )

    for k in ks:
        if k == 0:
            continue
        for eta in etas:
            if abs(eta) < 1e-12:
                continue
            U_env = build_intra_bath_unitary(d_A, env_kind, eta, delta=delta)
            res_by_p = {}
            for p in p_grid:
                res_by_p[p] = run_trajectory(
                    mod, U_S, u_se_map[p], U_env, d_A=d_A, k=k, n_steps=n_steps, dt=dt, compute_blp=(p in blp_ps)
                )
            row = summarize_config(k, eta, res_by_p)
            rows.append(row)
            print(
                f"  {row['k']:2d} {row['eta']:6.3f} | {row['aQ_weak']:+8.3f} {row['r2Q_weak']:6.3f} {row['aE_weak']:+8.3f} | "
                f"{row['pkQ_05']:8.4f} {row['intQ_05']:8.2f} {row['gain_int_05']:8.3f} {row['gain_int_002']:9.3f} | "
                f"{row['pur_02']:7.4f} {row['tdID_02']:9.4f} {row['max_blp']:8.4f}",
                flush=True,
            )
    return rows


def run_long_time_unitality_audit(
    mod: dict, U_S: np.ndarray, S_plus: np.ndarray, dt: float, n_long: int
) -> None:
    print("\n" + "=" * 96)
    print(f"LONG-TIME STEADY-STATE & UNITALITY AUDIT (N_steps={n_long}, T={n_long*dt:.0f}, p=0.10 & p=0.20)")
    print("Check whether rho_inf -> I/D (pur = 1/98 = 0.01020, D(rho, I/D) -> 0) breaks for k=1,2")
    print("=" * 96)
    configs = [
        ("Qutrit PSWAP", 3, "pswap", 1.0, [0, 1],    [0.0, 0.4, 0.8, 1.2, 0.5 * math.pi]),
        ("Qubit PSWAP",  2, "pswap", 1.0, [0, 1, 2], [0.0, 0.4, 0.8, 1.2, 0.5 * math.pi]),
        ("Qubit XXZ D=0", 2, "xxz",  0.0, [1, 2],    [0.4, 0.8, 1.2]),
        ("Qubit XXZ D=2", 2, "xxz",  2.0, [1, 2],    [0.4, 0.8, 1.2]),
    ]
    for p in [0.10, 0.20]:
        print(f"\n  --- p = {p:.2f} ---")
        print(
            f"  {'Model':16s} {'k':>2} {'eta':>6} | {'Purity':>8} {'D(rho,I/D)':>11} | "
            f"{'Q5(end)':>11} {'peak|Q5|':>9} {'intQ5':>9} | {'BLP':>8}"
        )
        print("  " + "-" * 94)
        U_se_q3, _ = build_qutrit_stinespring_unitary(mod["Q5"], p=p, gamma=1.0)
        U_se_q2, _ = build_qubit_setspace_unitary(mod["Q5"], p=p, gamma=1.0)
        for label, d_A, kind, delta, ks, etas in configs:
            U_se = U_se_q3 if d_A == 3 else U_se_q2
            for k in ks:
                eta_list = [0.0] if k == 0 else [e for e in etas if e > 0]
                for eta in eta_list:
                    U_env = build_intra_bath_unitary(d_A, kind, eta, delta=delta)
                    res = run_trajectory(
                        mod, U_S, U_se, U_env, d_A=d_A, k=k, n_steps=n_long, dt=dt, compute_blp=True
                    )
                    print(
                        f"  {label:16s} {k:2d} {eta:6.3f} | {res['purity']:8.5f} {res['td_to_I_D']:11.5f} | "
                        f"{res['end_Q5']:+11.4e} {res['peak_Q5']:9.5f} {res['int_Q5']:9.2f} | {res['blp']:8.4f}"
                    )


def main() -> None:
    parser = argparse.ArgumentParser(
        description="P2-1A: Non-Markovian Collision-Model Memory Tape in 1+1D Schwinger"
    )
    parser.add_argument("--n-steps", type=int, default=400, help="Steps per trajectory in p-sweep")
    parser.add_argument("--n-long", type=int, default=1200, help="Steps for steady-state audit")
    parser.add_argument("--dt", type=float, default=0.5, help="Schwinger unitary step dt")
    args = parser.parse_args()

    t0 = time.perf_counter()
    mod = build_pbc_cp_schwinger(N=6, m=0.25, g=1.0, a=1.0, L0_cut=2)
    print(f"Loaded CP-closed PBC Schwinger N={mod['N']}, D={mod['D']}, gap(pi)={mod['gap_pi']:.5f}")

    U_S = expm(-1j * args.dt * mod["H_pi"])
    S_plus = expm(1j * 0.4 * mod["Q5"])
    p_grid = [0.2, 0.1, 0.05, 0.02, 0.01, 0.005, 0.002]
    etas = [0.0, 0.25, 0.6, 1.0, 0.5 * math.pi]

    run_controls(mod, U_S, S_plus, dt=args.dt)

    run_sweep_block(
        "Realization 1: Exact W1A Qutrit Stinespring Tape (d_A=3, Partial-SWAP, k in {0,1})",
        mod, U_S, S_plus, d_A=3, env_kind="pswap", delta=1.0,
        etas=etas, ks=[0, 1], p_grid=p_grid, n_steps=args.n_steps, dt=args.dt,
    )

    run_sweep_block(
        "Realization 2A: Qubit Setspace Memory Tape (d_A=2, Partial-SWAP / Heisenberg Delta=1)",
        mod, U_S, S_plus, d_A=2, env_kind="pswap", delta=1.0,
        etas=etas, ks=[0, 1, 2], p_grid=p_grid, n_steps=args.n_steps, dt=args.dt,
    )

    run_sweep_block(
        "Realization 2B: Qubit Setspace Memory Tape (d_A=2, Anisotropic XXZ Delta=0.0)",
        mod, U_S, S_plus, d_A=2, env_kind="xxz", delta=0.0,
        etas=[0.0, 0.25, 0.6, 1.0], ks=[0, 1, 2], p_grid=p_grid, n_steps=args.n_steps, dt=args.dt,
    )

    run_sweep_block(
        "Realization 2C: Qubit Setspace Memory Tape (d_A=2, Anisotropic XXZ Delta=2.0)",
        mod, U_S, S_plus, d_A=2, env_kind="xxz", delta=2.0,
        etas=[0.0, 0.25, 0.6, 1.0], ks=[0, 1, 2], p_grid=p_grid, n_steps=args.n_steps, dt=args.dt,
    )

    run_long_time_unitality_audit(mod, U_S, S_plus, dt=args.dt, n_long=args.n_long)

    print(f"\nCompleted P2-1A simulation in {time.perf_counter() - t0:.2f} s.")


if __name__ == "__main__":
    main()
