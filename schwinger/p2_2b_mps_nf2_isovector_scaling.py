"""Setspace Phase 2, Track P2-2B: Large-N MPS/2TDVP Nf=2 Schwinger Isovector Scaling (N=6..20).

Attribution / Provenance (Hard Rule #0):
  inspired_by: "@WhatMatMeans"
  Built on the Setspace schematic originated by @WhatMatMeans, extending Wave 1C
  (wave1c_nf2_n8_scaling.py) from exact diagonalization (N <= 8) to N = 12, 16, 20
  using a custom U(1)_u x U(1)_d quantum-number-conserving MPS + exact D_W=7 MPO +
  2-site DMRG + symmetric 2-site TDVP engine in pure NumPy/SciPy.

Exact Hamiltonian (OBC Kogut-Susskind lattice Schwinger, Q_u = Q_d = 0):
  H = sum_{f} [ (1/2a) sum_{j=0}^{N-2} (sigma^+_{j,f} sigma^-_{j+1,f} + h.c.)
                + m sum_{k=0}^{N-1} (-1)^k (sigma^z_{k,f} + 1)/2 ]
      + (g^2 a / 2) sum_{j=0}^{N-2} (L_{tot,j} + c_j)^2
      + g^2 a sum_{j=0}^{N-2} alpha_j L_{iso,j}
  where:
    q_{k,f} = (sigma^z_{k,f} + (-1)^k) / 2,  L_{j,f} = sum_{k=0}^j q_{k,f},
    L_{tot,j} = L_{j,u} + L_{j,d},  L_{iso,j} = L_{j,u} - L_{j,d},
    IS-flux (theta_V): c_j = lw_j * sign * theta / (2 pi), alpha_j = 0,
    IV-flux (theta_u=+theta, theta_d=-theta): c_j = 0, alpha_j = lw_j * sign * theta / (2 pi).
  Default parameters: m = 0.25, g = 1.0, a = 1.0, sign = -1.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import json
import math
import os
import sys
import time
from itertools import combinations

os.environ.setdefault("OMP_NUM_THREADS", "1")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("MKL_NUM_THREADS", "1")
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(line_buffering=True)

import numpy as np
from scipy import sparse
from scipy.sparse.linalg import eigsh, expm_multiply

_QN_STRIDE = 1024  # packs (qu, qd) -> qu * 1024 + qd safely for |qd| < 500


def _pack_qn(qu: int, qd: int) -> int:
    return qu * _QN_STRIDE + qd


def _unpack_qn(q: int) -> tuple[int, int]:
    qu = round(q / _QN_STRIDE)
    qd = q - _QN_STRIDE * qu
    return qu, qd


# ---------------------------------------------------------------------------
# Exact Diagonalization Reference (for Positive Control C0 at N=6, 8)
# ---------------------------------------------------------------------------

def _ed_single_flavor_ops(N: int, Q_target: int, m: float, a: float = 1.0) -> dict:
    n_ones = N // 2 + Q_target
    basis = np.array(
        [sum(1 << i for i in ones) for ones in combinations(range(N), n_ones)],
        dtype=np.int64,
    )
    idx = {int(s): i for i, s in enumerate(basis)}
    D = len(basis)
    rows, cols, vals = [], [], []
    diag_mass = np.zeros(D, dtype=float)
    L_mat = np.zeros((D, N - 1), dtype=float)
    npairs_diag = np.zeros(D, dtype=float)
    q_left_diag = np.zeros(D, dtype=float)
    signs_k = np.array([(-1.0) ** k for k in range(N)], dtype=float)
    half = N // 2

    for r, s in enumerate(basis):
        s_int = int(s)
        sz = np.array([1.0 if ((s_int >> k) & 1) else -1.0 for k in range(N)])
        q = 0.5 * (sz + signs_k)
        diag_mass[r] = m * float(np.sum(signs_k * 0.5 * (sz + 1.0)))
        npairs_diag[r] = 0.5 * float(np.sum(0.5 * (1.0 + signs_k * sz)))
        L_mat[r] = np.cumsum(q[:-1])
        q_left_diag[r] = float(np.sum(q[:half]))
        for j in range(N - 1):
            if ((s_int >> j) & 1) != ((s_int >> (j + 1)) & 1):
                c = idx[s_int ^ (1 << j) ^ (1 << (j + 1))]
                rows.append(r)
                cols.append(c)
                vals.append(1.0 / (2.0 * a))

    H_free = (
        sparse.csr_matrix((vals, (rows, cols)), shape=(D, D), dtype=float)
        + sparse.diags(diag_mass, dtype=float)
    )
    return {
        "basis": basis,
        "D": D,
        "H_free": H_free,
        "L_mat": L_mat,
        "npairs_diag": npairs_diag,
        "q_left_diag": q_left_diag,
    }


def ed_build_system(
    N: int,
    nf: int,
    m: float = 0.25,
    g: float = 1.0,
    a: float = 1.0,
    sign: int = -1,
    lw: np.ndarray | None = None,
) -> dict:
    if lw is None:
        lw = np.ones(N - 1, dtype=float)
    if nf == 1:
        ops = _ed_single_flavor_ops(N, 0, m, a)
        D = ops["D"]
        half = N // 2
        a_idx = np.zeros(D, dtype=np.int64)
        b_idx = np.zeros(D, dtype=np.int64)
        for k in range(half):
            a_idx |= ((ops["basis"] >> k) & 1) << k
            b_idx |= ((ops["basis"] >> (k + half)) & 1) << k

        def el_diag(theta: float) -> np.ndarray:
            th = lw * (sign * theta / (2.0 * np.pi))
            return 0.5 * (g ** 2) * a * np.sum((ops["L_mat"] + th) ** 2, axis=1)

        def H_fn(theta: float) -> sparse.csr_matrix:
            return ops["H_free"] + sparse.diags(el_diag(theta), dtype=float)

        return {
            "D": D,
            "H_fn": H_fn,
            "el_diag": el_diag,
            "npairs_diag": ops["npairs_diag"],
            "q_left_tot": ops["q_left_diag"],
            "q_left_iso": np.zeros(D, dtype=float),
            "half_a_idx": a_idx,
            "half_b_idx": b_idx,
            "half_dim": 1 << half,
        }

    ops_u = _ed_single_flavor_ops(N, 0, m, a)
    ops_d = _ed_single_flavor_ops(N, 0, m, a)
    Du, Dd = ops_u["D"], ops_d["D"]
    D = Du * Dd
    H_free = sparse.kron(ops_u["H_free"], sparse.eye(Dd, format="csr"), format="csr") + sparse.kron(
        sparse.eye(Du, format="csr"), ops_d["H_free"], format="csr"
    )
    L_tot = (ops_u["L_mat"][:, None, :] + ops_d["L_mat"][None, :, :]).reshape(D, N - 1)
    L_iso = (ops_u["L_mat"][:, None, :] - ops_d["L_mat"][None, :, :]).reshape(D, N - 1)
    npairs_tot = (ops_u["npairs_diag"][:, None] + ops_d["npairs_diag"][None, :]).reshape(D)
    q_left_tot = (ops_u["q_left_diag"][:, None] + ops_d["q_left_diag"][None, :]).reshape(D)
    q_left_iso = (ops_u["q_left_diag"][:, None] - ops_d["q_left_diag"][None, :]).reshape(D)

    def el_diag(theta: float) -> np.ndarray:
        th = lw * (sign * theta / (2.0 * np.pi))
        return 0.5 * (g ** 2) * a * np.sum((L_tot + th) ** 2, axis=1)

    def H_fn(theta: float) -> sparse.csr_matrix:
        return H_free + sparse.diags(el_diag(theta), dtype=float)

    def H_iv_fn(theta: float) -> sparse.csr_matrix:
        L_iso_w = L_iso @ lw
        return H_fn(0.0) + sparse.diags(
            (g ** 2) * a * (sign * theta / (2.0 * np.pi)) * L_iso_w, dtype=float
        )

    half = N // 2
    sub_u = np.zeros(Du, dtype=np.int64)
    rest_u = np.zeros(Du, dtype=np.int64)
    sub_d = np.zeros(Dd, dtype=np.int64)
    rest_d = np.zeros(Dd, dtype=np.int64)
    for k in range(half):
        sub_u |= ((ops_u["basis"] >> k) & 1) << k
        rest_u |= ((ops_u["basis"] >> (k + half)) & 1) << k
        sub_d |= ((ops_d["basis"] >> k) & 1) << k
        rest_d |= ((ops_d["basis"] >> (k + half)) & 1) << k
    a_idx = (sub_u[:, None] | (sub_d[None, :] << half)).reshape(D)
    b_idx = (rest_u[:, None] | (rest_d[None, :] << half)).reshape(D)

    return {
        "D": D,
        "Du": Du,
        "Dd": Dd,
        "H_fn": H_fn,
        "H_iv_fn": H_iv_fn,
        "el_diag": el_diag,
        "npairs_diag": npairs_tot,
        "q_left_tot": q_left_tot,
        "q_left_iso": q_left_iso,
        "half_a_idx": a_idx,
        "half_b_idx": b_idx,
        "half_dim": 1 << (2 * half),
    }


def ed_run_cycles(
    ops: dict,
    mode: str,
    th_max: float,
    T: float,
    steps: int,
    n_cycles: int,
    nf: int,
) -> dict:
    H0 = ops["H_fn"](0.0)
    ev, vec = eigsh(H0, k=3 if nf == 2 else 2, which="SA")
    order = np.argsort(ev)
    ev, vec = ev[order], vec[:, order]
    psi0 = vec[:, 0].astype(complex)
    pi0 = vec[:, 1].astype(complex) if nf == 2 else None

    if mode == "iv":
        H_fwd = [ops["H_iv_fn"](th_max * (s + 0.5) / steps) for s in range(steps)]
    else:
        H_fwd = [ops["H_fn"](th_max * (s + 0.5) / steps) for s in range(steps)]

    dt = T / steps
    el0_diag = ops["el_diag"](0.0)
    vac_pairs = float(np.real(np.vdot(psi0, ops["npairs_diag"] * psi0)))
    vac_el = float(np.real(np.vdot(psi0, el0_diag * psi0)))
    vac_q2 = float(np.real(np.vdot(psi0, (ops["q_left_tot"] ** 2) * psi0)))
    vac_qi2 = float(np.real(np.vdot(psi0, (ops["q_left_iso"] ** 2) * psi0)))

    psi = psi0.copy()
    rows = []
    for M in range(1, n_cycles + 1):
        for H_s in H_fwd:
            psi = expm_multiply(-1j * H_s * dt, psi)
        for H_s in reversed(H_fwd):
            psi = expm_multiply(-1j * H_s * dt, psi)
        L_e = float(abs(np.vdot(psi0, psi)) ** 2)
        dp = float(np.real(np.vdot(psi, ops["npairs_diag"] * psi))) - vac_pairs
        d_el = float(np.real(np.vdot(psi, el0_diag * psi))) - vac_el
        dq2 = float(np.real(np.vdot(psi, (ops["q_left_tot"] ** 2) * psi))) - vac_q2
        dqi2 = float(np.real(np.vdot(psi, (ops["q_left_iso"] ** 2) * psi))) - vac_qi2
        dh = ops["half_dim"]
        mat = np.zeros((dh, dh), dtype=complex)
        mat[ops["half_a_idx"], ops["half_b_idx"]] = psi
        sv = np.linalg.svd(mat, compute_uv=False)
        p = sv ** 2
        p = p[p > 1e-14]
        Sh = float(-np.sum(p * np.log2(p)))
        row = {
            "M": M,
            "L": L_e,
            "Sh": Sh,
            "dN_pairs": dp,
            "dE_el": d_el,
            "el_per_pair": d_el / dp if abs(dp) > 1e-7 else float("nan"),
            "dq_tot2": dq2,
            "dq_iso2": dqi2,
            "p_pi0": float(abs(np.vdot(pi0, psi)) ** 2) if pi0 is not None else 0.0,
        }
        rows.append(row)
    return {"E0": float(ev[0]), "E1": float(ev[1]), "rows": rows}


# ---------------------------------------------------------------------------
# U(1)_u x U(1)_d Integer-Packed Block-Sparse MPS + Exact D_W=5/7 MPO Engine
# ---------------------------------------------------------------------------

class SchwingerModelSpec:
    """Exact MPO representation of N_f=1 (D_W=5) and N_f=2 (D_W=7) Schwinger chains."""

    def __init__(
        self,
        N: int,
        nf: int,
        m: float = 0.25,
        g: float = 1.0,
        a: float = 1.0,
        sign: int = -1,
        lw: np.ndarray | None = None,
    ) -> None:
        self.N = N
        self.nf = nf
        self.m = m
        self.g = g
        self.a = a
        self.sign = sign
        self.lw = np.ones(N - 1, dtype=float) if lw is None else np.asarray(lw, dtype=float)
        assert len(self.lw) == N - 1

        if nf == 1:
            self.d = 2
            self.DW = 5
            self.mpo_dq = [0, 0, 1, -1, 0]
            self.dq = [[b - (k & 1) for b in range(2)] for k in range(N)]
            self.q_tot = np.array([[float(b - (k & 1)) for b in range(2)] for k in range(N)], dtype=float)
            self.q_iso = np.zeros((N, 2), dtype=float)
            self.mass_term = np.array([[m * ((-1.0) ** k) * b for b in range(2)] for k in range(N)], dtype=float)
            self.npairs_term = np.array(
                [[0.5 * 0.5 * (1.0 + ((-1.0) ** k) * (2.0 * b - 1.0)) for b in range(2)] for k in range(N)],
                dtype=float,
            )
            hop = 1.0 / (2.0 * a)
            self.hop_transitions = [
                (0, 2, [(1, 0, hop)]),
                (2, 1, [(0, 1, 1.0)]),
                (0, 3, [(0, 1, hop)]),
                (3, 1, [(1, 0, 1.0)]),
            ]
            self.q_channel = 4
        elif nf == 2:
            self.d = 4
            self.DW = 7
            self.mpo_dq = [0, 0, _pack_qn(1, 0), _pack_qn(-1, 0), _pack_qn(0, 1), _pack_qn(0, -1), 0]
            self.dq = [
                [_pack_qn((s >> 1) - (k & 1), (s & 1) - (k & 1)) for s in range(4)]
                for k in range(N)
            ]
            self.q_tot = np.array(
                [[float(((s >> 1) - (k & 1)) + ((s & 1) - (k & 1))) for s in range(4)] for k in range(N)],
                dtype=float,
            )
            self.q_iso = np.array(
                [[float(((s >> 1) - (k & 1)) - ((s & 1) - (k & 1))) for s in range(4)] for k in range(N)],
                dtype=float,
            )
            self.mass_term = np.array(
                [[m * ((-1.0) ** k) * ((s >> 1) + (s & 1)) for s in range(4)] for k in range(N)],
                dtype=float,
            )
            self.npairs_term = np.array(
                [
                    [
                        0.25 * (
                            (1.0 + ((-1.0) ** k) * (2.0 * (s >> 1) - 1.0))
                            + (1.0 + ((-1.0) ** k) * (2.0 * (s & 1) - 1.0))
                        )
                        for s in range(4)
                    ]
                    for k in range(N)
                ],
                dtype=float,
            )
            hop = 1.0 / (2.0 * a)
            self.hop_transitions = [
                (0, 2, [(2, 0, hop), (3, 1, hop)]),
                (2, 1, [(0, 2, 1.0), (1, 3, 1.0)]),
                (0, 3, [(0, 2, hop), (1, 3, hop)]),
                (3, 1, [(2, 0, 1.0), (3, 1, 1.0)]),
                (0, 4, [(1, 0, hop), (3, 2, hop)]),
                (4, 1, [(0, 1, 1.0), (2, 3, 1.0)]),
                (0, 5, [(0, 1, hop), (2, 3, hop)]),
                (5, 1, [(1, 0, 1.0), (3, 2, 1.0)]),
            ]
            self.q_channel = 6
        else:
            raise ValueError(f"Unsupported nf={nf}")

        self.q_zero = 0
        self.p_ud_perm = [0, 2, 1, 3] if nf == 2 else [0, 1]

    def build_mpo(self, theta_tot: float = 0.0, theta_iso: float = 0.0, include_kinetic: bool = True) -> list[list[tuple[int, int, str, object]]]:
        N, g, a, sign = self.N, self.g, self.a, self.sign
        c_vec = self.lw * (sign * theta_tot / (2.0 * np.pi))
        alpha_vec = self.lw * (sign * theta_iso / (2.0 * np.pi))

        c_suf = np.zeros(N, dtype=float)
        a_suf = np.zeros(N, dtype=float)
        if N >= 2:
            c_suf[: N - 1] = np.cumsum(c_vec[::-1])[::-1]
            a_suf[: N - 1] = np.cumsum(alpha_vec[::-1])[::-1]
        c_const = 0.5 * (g ** 2) * a * float(np.sum(c_vec ** 2))

        qc = self.q_channel
        mpo: list[list[tuple[int, int, str, object]]] = []
        for k in range(N):
            trans: list[tuple[int, int, str, object]] = [
                (0, 0, "I", None),
                (1, 1, "I", None),
            ]
            if k < N - 2:
                trans.append((qc, qc, "I", None))

            h_diag = np.zeros(self.d, dtype=float)
            if include_kinetic:
                h_diag = h_diag + self.mass_term[k]
            if k <= N - 2:
                wt = N - 1 - k
                h_diag = (
                    h_diag
                    + 0.5 * (g ** 2) * a * wt * (self.q_tot[k] ** 2)
                    + (g ** 2) * a * c_suf[k] * self.q_tot[k]
                    + (g ** 2) * a * a_suf[k] * self.q_iso[k]
                )
            if k == 0 and abs(c_const) > 0.0:
                h_diag = h_diag + c_const

            if np.any(h_diag != 0.0):
                trans.append((0, 1, "diag", h_diag))

            if include_kinetic:
                for wL, wR, pairs in self.hop_transitions:
                    trans.append((wL, wR, "pairs", pairs))

            if k < N - 2:
                q_k = self.q_tot[k]
                if np.any(q_k != 0.0):
                    trans.append((0, qc, "diag", q_k))
            if 0 < k <= N - 2:
                wt_q = (g ** 2) * a * (N - 1 - k) * self.q_tot[k]
                if np.any(wt_q != 0.0):
                    trans.append((qc, 1, "diag", wt_q))

            mpo.append(trans)
        return mpo

    def precompute_2site_mpos(self, mpo: list[list]) -> list[list]:
        return [_build_2site_mpo_entries(self, mpo[j], mpo[j + 1]) for j in range(self.N - 1)]


def _build_2site_mpo_entries(
    spec: SchwingerModelSpec,
    Wj: list,
    Wj1: list,
) -> list[tuple[int, int, str, object]]:
    """Build compact 2-site MPO transition list (wL, wR, kind, payload) for bond (j, j+1).

    kind == 'I': identity on both sites (payload = 1.0)
    kind == 'diag2': diagonal vector of length d*d (payload = 1D float array)
    kind == 'mat2': sparse transitions (sb12, sk12, coeff) -> list of (sb12, sk12, coeff)
    """
    d = spec.d
    left_mats: dict[tuple[int, int], np.ndarray] = {}
    for wL, wM, kind, payload in Wj:
        mat = left_mats.get((wL, wM))
        if mat is None:
            mat = np.zeros((d, d), dtype=float)
            left_mats[(wL, wM)] = mat
        if kind == "I":
            np.fill_diagonal(mat, mat.diagonal() + 1.0)
        elif kind == "diag":
            np.fill_diagonal(mat, mat.diagonal() + payload)
        else:
            for sb, sk, c in payload:
                mat[sb, sk] += c

    right_mats: dict[tuple[int, int], np.ndarray] = {}
    for wM, wR, kind, payload in Wj1:
        mat = right_mats.get((wM, wR))
        if mat is None:
            mat = np.zeros((d, d), dtype=float)
            right_mats[(wM, wR)] = mat
        if kind == "I":
            np.fill_diagonal(mat, mat.diagonal() + 1.0)
        elif kind == "diag":
            np.fill_diagonal(mat, mat.diagonal() + payload)
        else:
            for sb, sk, c in payload:
                mat[sb, sk] += c

    comb: dict[tuple[int, int], np.ndarray] = {}
    for (wL, wM), l_mat in left_mats.items():
        for (wM2, wR), r_mat in right_mats.items():
            if wM != wM2:
                continue
            kron = np.kron(l_mat, r_mat)  # (d*d, d*d), indexed by s1*d + s2
            key = (wL, wR)
            if key in comb:
                comb[key] = comb[key] + kron
            else:
                comb[key] = kron

    eye_dd = np.eye(d * d, dtype=float)
    entries = []
    for (wL, wR), mat in comb.items():
        if not np.any(mat != 0.0):
            continue
        if np.allclose(mat, eye_dd, atol=1e-15, rtol=0.0):
            entries.append((wL, wR, "I", None))
        elif np.all(mat == np.diag(np.diag(mat))):
            entries.append((wL, wR, "diag2", np.diag(mat).copy()))
        else:
            sb_idx, sk_idx = np.nonzero(mat)
            pairs = [(int(sb), int(sk), float(mat[sb, sk])) for sb, sk in zip(sb_idx, sk_idx)]
            entries.append((wL, wR, "mat2", pairs))
    return entries


def init_random_q0_mps(spec: SchwingerModelSpec, seed: int = 0) -> list[dict[tuple[int, int], np.ndarray]]:
    rng = np.random.default_rng(seed)
    N = spec.N

    def _valid_qn(q: int) -> bool:
        if spec.nf == 1:
            return abs(q) <= 2
        qu, qd = _unpack_qn(q)
        return abs(qu) <= 2 and abs(qd) <= 2

    fwd = [set() for _ in range(N + 1)]
    fwd[0].add(0)
    for k in range(N):
        dq_k = spec.dq[k]
        for qL in fwd[k]:
            for s in range(spec.d):
                qR = qL + dq_k[s]
                if _valid_qn(qR):
                    fwd[k + 1].add(qR)
    bwd = [set() for _ in range(N + 1)]
    bwd[N].add(0)
    for k in range(N - 1, -1, -1):
        dq_k = spec.dq[k]
        for qR in bwd[k + 1]:
            for s in range(spec.d):
                qL = qR - dq_k[s]
                if qL in fwd[k]:
                    bwd[k].add(qL)
    valid = [fwd[k] & bwd[k] for k in range(N + 1)]
    dims = [{q: (1 if k in (0, N) else 2) for q in valid[k]} for k in range(N + 1)]
    tensors = []
    for k in range(N):
        blk = {}
        dq_k = spec.dq[k]
        for qL in valid[k]:
            for s in range(spec.d):
                qR = qL + dq_k[s]
                if qR in valid[k + 1]:
                    blk[(qL, s)] = rng.normal(size=(dims[k][qL], dims[k + 1][qR])) + 0j
        tensors.append(blk)
    for k in range(N - 1, 0, -1):
        right_canon_site(spec, tensors, k)
    nrm = mps_norm_center(tensors[0])
    for key in tensors[0]:
        tensors[0][key] /= nrm
    return tensors


def mps_norm_center(site_dict: dict) -> float:
    return math.sqrt(sum(float(np.vdot(v, v).real) for v in site_dict.values()))


def right_canon_site(spec: SchwingerModelSpec, mps: list[dict], k: int) -> None:
    by_qL: dict[int, list[tuple[int, np.ndarray]]] = {}
    for (qL, s), mat in mps[k].items():
        by_qL.setdefault(qL, []).append((s, mat))
    new_k = {}
    r_blocks = {}
    for qL, items in by_qL.items():
        cols = [mat for _, mat in items]
        widths = [mat.shape[1] for mat in cols]
        big = np.hstack(cols)
        U, S, Vh = np.linalg.svd(big, full_matrices=False)
        keep = S > 1e-14
        if not np.any(keep):
            keep[0] = True
        U = U[:, keep]
        S = S[keep]
        Vh = Vh[keep, :]
        r_blocks[qL] = U * S[None, :]
        off = 0
        for (s, _), w in zip(items, widths):
            new_k[(qL, s)] = Vh[:, off : off + w].copy()
            off += w
    mps[k] = new_k
    if k > 0:
        dq_prev = spec.dq[k - 1]
        new_prev = {}
        for (qLm, s), mat in mps[k - 1].items():
            qL = qLm + dq_prev[s]
            if qL in r_blocks:
                new_prev[(qLm, s)] = mat @ r_blocks[qL]
        mps[k - 1] = new_prev


def left_canon_site(spec: SchwingerModelSpec, mps: list[dict], k: int) -> None:
    dq_k = spec.dq[k]
    by_qR: dict[int, list[tuple[int, int, np.ndarray]]] = {}
    for (qL, s), mat in mps[k].items():
        qR = qL + dq_k[s]
        by_qR.setdefault(qR, []).append((qL, s, mat))
    new_k = {}
    l_blocks = {}
    for qR, items in by_qR.items():
        rows = [mat for _, _, mat in items]
        heights = [mat.shape[0] for mat in rows]
        big = np.vstack(rows)
        U, S, Vh = np.linalg.svd(big, full_matrices=False)
        keep = S > 1e-14
        if not np.any(keep):
            keep[0] = True
        U = U[:, keep]
        S = S[keep]
        Vh = Vh[keep, :]
        l_blocks[qR] = S[:, None] * Vh
        off = 0
        for (qL, s, _), h in zip(items, heights):
            new_k[(qL, s)] = U[off : off + h, :].copy()
            off += h
    mps[k] = new_k
    if k + 1 < spec.N:
        new_next = {}
        for (qR, s), mat in mps[k + 1].items():
            if qR in l_blocks:
                new_next[(qR, s)] = l_blocks[qR] @ mat
        mps[k + 1] = new_next


def update_L_env(
    spec: SchwingerModelSpec,
    L_prev: dict[tuple[int, int], np.ndarray],
    A_k: dict[tuple[int, int], np.ndarray],
    W_k: list[tuple[int, int, str, object]],
    k: int,
) -> dict[tuple[int, int], np.ndarray]:
    L_next: dict[tuple[int, int], np.ndarray] = {}
    by_wL: list[dict[int, np.ndarray]] = [{} for _ in range(spec.DW)]
    for (wL, q_ket_L), mat in L_prev.items():
        by_wL[wL][q_ket_L] = mat
    dq_k = spec.dq[k]
    mpo_dq = spec.mpo_dq

    for wL, wR, kind, payload in W_k:
        Lw = by_wL[wL]
        if not Lw:
            continue
        dq_mpo_L = mpo_dq[wL]
        if kind == "I":
            for (q_ket_L, s), Ak_ket in A_k.items():
                L_blk = Lw.get(q_ket_L)
                if L_blk is None:
                    continue
                Ak_bra = A_k.get((q_ket_L + dq_mpo_L, s))
                if Ak_bra is None:
                    continue
                term = Ak_bra.conj().T @ (L_blk @ Ak_ket)
                key = (wR, q_ket_L + dq_k[s])
                if key in L_next:
                    L_next[key] = L_next[key] + term
                else:
                    L_next[key] = term
        elif kind == "diag":
            diag_vals = payload
            for (q_ket_L, s), Ak_ket in A_k.items():
                c = float(diag_vals[s])
                if c == 0.0:
                    continue
                L_blk = Lw.get(q_ket_L)
                if L_blk is None:
                    continue
                Ak_bra = A_k.get((q_ket_L + dq_mpo_L, s))
                if Ak_bra is None:
                    continue
                term = c * (Ak_bra.conj().T @ (L_blk @ Ak_ket))
                key = (wR, q_ket_L + dq_k[s])
                if key in L_next:
                    L_next[key] = L_next[key] + term
                else:
                    L_next[key] = term
        elif kind == "pairs":
            for sb, sk, coeff in payload:
                dq_sk = dq_k[sk]
                for q_ket_L, L_blk in Lw.items():
                    Ak_ket = A_k.get((q_ket_L, sk))
                    if Ak_ket is None:
                        continue
                    Ak_bra = A_k.get((q_ket_L + dq_mpo_L, sb))
                    if Ak_bra is None:
                        continue
                    term = coeff * (Ak_bra.conj().T @ (L_blk @ Ak_ket))
                    key = (wR, q_ket_L + dq_sk)
                    if key in L_next:
                        L_next[key] = L_next[key] + term
                    else:
                        L_next[key] = term
    return L_next


def update_R_env(
    spec: SchwingerModelSpec,
    R_next: dict[tuple[int, int], np.ndarray],
    A_k: dict[tuple[int, int], np.ndarray],
    W_k: list[tuple[int, int, str, object]],
    k: int,
) -> dict[tuple[int, int], np.ndarray]:
    R_prev: dict[tuple[int, int], np.ndarray] = {}
    by_wR: list[dict[int, np.ndarray]] = [{} for _ in range(spec.DW)]
    for (wR, q_ket_R), mat in R_next.items():
        by_wR[wR][q_ket_R] = mat
    dq_k = spec.dq[k]
    mpo_dq = spec.mpo_dq

    for wL, wR, kind, payload in W_k:
        Rw = by_wR[wR]
        if not Rw:
            continue
        dq_mpo_L = mpo_dq[wL]
        dq_mpo_R = mpo_dq[wR]
        if kind == "I":
            for (q_ket_L, s), Ak_ket in A_k.items():
                R_blk = Rw.get(q_ket_L + dq_k[s])
                if R_blk is None:
                    continue
                Ak_bra = A_k.get((q_ket_L + dq_mpo_L, s))
                if Ak_bra is None:
                    continue
                term = Ak_bra.conj() @ (R_blk @ Ak_ket.T)
                key = (wL, q_ket_L)
                if key in R_prev:
                    R_prev[key] = R_prev[key] + term
                else:
                    R_prev[key] = term
        elif kind == "diag":
            diag_vals = payload
            for (q_ket_L, s), Ak_ket in A_k.items():
                c = float(diag_vals[s])
                if c == 0.0:
                    continue
                R_blk = Rw.get(q_ket_L + dq_k[s])
                if R_blk is None:
                    continue
                Ak_bra = A_k.get((q_ket_L + dq_mpo_L, s))
                if Ak_bra is None:
                    continue
                term = c * (Ak_bra.conj() @ (R_blk @ Ak_ket.T))
                key = (wL, q_ket_L)
                if key in R_prev:
                    R_prev[key] = R_prev[key] + term
                else:
                    R_prev[key] = term
        elif kind == "pairs":
            for sb, sk, coeff in payload:
                dq_sk = dq_k[sk]
                dq_sb = dq_k[sb]
                for (q_ket_L, s_val), Ak_ket in A_k.items():
                    if s_val != sk:
                        continue
                    q_ket_R = q_ket_L + dq_sk
                    R_blk = Rw.get(q_ket_R)
                    if R_blk is None:
                        continue
                    q_bra_L = q_ket_R + dq_mpo_R - dq_sb
                    Ak_bra = A_k.get((q_bra_L, sb))
                    if Ak_bra is None:
                        continue
                    term = coeff * (Ak_bra.conj() @ (R_blk @ Ak_ket.T))
                    key = (wL, q_ket_L)
                    if key in R_prev:
                        R_prev[key] = R_prev[key] + term
                    else:
                        R_prev[key] = term
    return R_prev


def init_L0(spec: SchwingerModelSpec) -> dict[tuple[int, int], np.ndarray]:
    return {(0, 0): np.ones((1, 1), dtype=np.complex128)}


def init_RN(spec: SchwingerModelSpec) -> dict[tuple[int, int], np.ndarray]:
    return {(1, 0): np.ones((1, 1), dtype=np.complex128)}


def build_all_R_envs(
    spec: SchwingerModelSpec,
    mps: list[dict],
    mpo: list[list],
) -> list[dict]:
    N = spec.N
    R_envs = [None] * (N + 1)
    R_envs[N] = init_RN(spec)
    for k in range(N - 1, -1, -1):
        R_envs[k] = update_R_env(spec, R_envs[k + 1], mps[k], mpo[k], k)
    return R_envs


# ---------------------------------------------------------------------------
# Fast Batched 2-Site & 1-Site Effective Hamiltonian Matvecs
# ---------------------------------------------------------------------------

def _precompute_2site_fast_ops(
    spec: SchwingerModelSpec,
    w2_entries: list[tuple[int, int, str, object]],
    L_j: dict[tuple[int, int], np.ndarray],
    R_j2: dict[tuple[int, int], np.ndarray],
    keys: list[tuple[int, int, int, int]],
    shapes: list[tuple[int, int]],
) -> tuple[callable, int]:
    """Group Theta by (qL, qR, s12) -> batched (L @ theta @ R.T) per (qL, qR, wL, wR)."""
    d = spec.d
    # Group flat blocks by (qL, qR)
    qr_groups: dict[tuple[int, int], list[tuple[int, int, int, int, int]]] = {}
    pos = 0
    for (qL, s1, s2, qR), (h, w) in zip(keys, shapes):
        sz = h * w
        qr_groups.setdefault((qL, qR), []).append((s1 * d + s2, pos, pos + sz, h, w))
        pos += sz
    total_dim = pos

    # For each (qL, qR), build a slice mapping s12 -> slice index in stacked (m, h, w)
    # Wait: in memory, `keys` are sorted by (qL, s1, s2, qR)! So for a fixed (qL, qR),
    # are the s12 blocks contiguous in `vec`? Not necessarily because qR is the last key!
    # We can reorder or build a compact index map, OR copy into packed (m, h, w) once per matvec?
    # Better: pack `vec` into (qL, qR) contiguous layout BEFORE Lanczos, and unpack AFTER!
    # Wait: even simpler! Return pack/unpack or build matvec directly in packed (qL, qR) order!
    # Even better: `form_2site_tensor` can ALREADY return keys sorted by `(qL, qR, s1, s2)`!
    # Look how clean that is: if `keys` are sorted by `(qL, qR, s1, s2)`, then ALL `s12` for `(qL, qR)`
    # ARE ALREADY ONE CONTIGUOUS SLICE `vec[start:end].reshape(m, h, w)` -> ZERO COPY!
    qr_meta: dict[tuple[int, int], tuple[int, int, int, int, int, dict[int, int]]] = {}
    # Verify contiguity & build metadata
    qr_idx_list = []
    cur_qr = None
    for idx_k, (qL, s1, s2, qR) in enumerate(keys):
        pass
    # Build directly from qr_groups (already grouped cleanly)
    # Reorder map? No, let's make form_2site_tensor sort by (qL, qR, s1, s2) so it's 100% zero-copy!
    raise_noncontig = False
    qr_slices: list[tuple[tuple[int, int], int, int, int, int, int, dict[int, int]]] = []
    for qr, items in qr_groups.items():
        # Check contiguity
        items.sort(key=lambda x: x[0])
        s_start = items[0][1]
        expected = s_start
        h0, w0 = items[0][3], items[0][4]
        s12_to_local = {}
        for local_i, (s12, ps, pe, h, w) in enumerate(items):
            if ps != expected:
                raise_noncontig = True
            expected = pe
            s12_to_local[s12] = local_i
        qr_slices.append((qr, s_start, expected, len(items), h0, w0, s12_to_local))

    if raise_noncontig:
        raise RuntimeError("2-site keys must be sorted by (qL, qR, s1, s2) for zero-copy batching")

    qr_to_idx = {item[0]: i for i, item in enumerate(qr_slices)}
    # Slice views spec: (s_start, s_end, m, h, w)
    pack_specs = [(s, e, m, h, w) for (_, s, e, m, h, w, _) in qr_slices]

    L_by_w: list[dict[int, np.ndarray]] = [{} for _ in range(spec.DW)]
    for (wL, qk), mat in L_j.items():
        L_by_w[wL][qk] = mat
    R_by_w: list[dict[int, np.ndarray]] = [{} for _ in range(spec.DW)]
    for (wR, qk), mat in R_j2.items():
        R_by_w[wR][qk] = mat

    # Precompute batched contractions:
    # Step A: unique (idx_ket_qr, wL) -> L_blk @ theta_3d  (shape (m_k, h_b, w_k))
    l_tasks: list[tuple[int, np.ndarray]] = []
    l_cache: dict[tuple[int, int], int] = {}
    # Step B: per idx_bra_qr, list of ops: (l_idx, R_T, kind, op_data)
    #   kind == 'I': add l_res[l_idx] @ R_T directly (when s12_map is identity)
    #   kind == 'diag2': multiply by 1D weight[:, None, None]
    #   kind == 'mat2': C_mat @ (l_res[l_idx] @ R_T).reshape(m_k, h_b*w_b) -> reshape(m_b, h_b, w_b)
    by_bra: list[list[tuple[int, np.ndarray, str, object]]] = [[] for _ in range(len(qr_slices))]

    mpo_dq = spec.mpo_dq
    for wL, wR, kind, payload in w2_entries:
        Lw = L_by_w[wL]
        Rw = R_by_w[wR]
        if not Lw or not Rw:
            continue
        dqL = mpo_dq[wL]
        dqR = mpo_dq[wR]
        for idx_ket, ((q_ket_L, q_ket_R), _, _, mk, hk, wk, sk_map) in enumerate(qr_slices):
            L_blk = Lw.get(q_ket_L)
            if L_blk is None:
                continue
            R_blk = Rw.get(q_ket_R)
            if R_blk is None:
                continue
            q_bra_L = q_ket_L + dqL
            q_bra_R = q_ket_R + dqR
            idx_bra = qr_to_idx.get((q_bra_L, q_bra_R))
            if idx_bra is None:
                continue
            _, _, _, mb, hb, wb, sb_map = qr_slices[idx_bra]

            if kind == "I":
                if mk == mb and sk_map == sb_map:
                    op_kind, op_data = "I", None
                else:
                    # Subset diagonal map
                    pairs = [(sb_map[s12], sk_map[s12], 1.0) for s12 in sk_map if s12 in sb_map]
                    if not pairs:
                        continue
                    cmat = np.zeros((mb, mk), dtype=np.complex128)
                    for ib, ik, c in pairs:
                        cmat[ib, ik] = c
                    op_kind, op_data = "mat2", cmat
            elif kind == "diag2":
                if mk == mb and sk_map == sb_map:
                    diag_w = np.array([payload[s12] for s12 in sorted(sk_map, key=sk_map.get)], dtype=np.complex128)
                    if not np.any(diag_w != 0.0):
                        continue
                    op_kind, op_data = "diag2", diag_w[:, None, None]
                else:
                    cmat = np.zeros((mb, mk), dtype=np.complex128)
                    any_nz = False
                    for s12, ik in sk_map.items():
                        ib = sb_map.get(s12)
                        if ib is not None and payload[s12] != 0.0:
                            cmat[ib, ik] = payload[s12]
                            any_nz = True
                    if not any_nz:
                        continue
                    op_kind, op_data = "mat2", cmat
            else:  # mat2
                cmat = np.zeros((mb, mk), dtype=np.complex128)
                any_nz = False
                for sb12, sk12, coeff in payload:
                    ik = sk_map.get(sk12)
                    if ik is None:
                        continue
                    ib = sb_map.get(sb12)
                    if ib is None:
                        continue
                    cmat[ib, ik] += coeff
                    any_nz = True
                if not any_nz:
                    continue
                op_kind, op_data = "mat2", cmat

            lk = (idx_ket, wL)
            l_idx = l_cache.get(lk)
            if l_idx is None:
                l_idx = len(l_tasks)
                l_cache[lk] = l_idx
                l_tasks.append((idx_ket, L_blk))
            by_bra[idx_bra].append((l_idx, R_blk.T, op_kind, op_data))

    def matvec(vec: np.ndarray) -> np.ndarray:
        views = [vec[s:e].reshape(m, h, w) for (s, e, m, h, w) in pack_specs]
        l_res = [L_blk @ views[idx_ket] for idx_ket, L_blk in l_tasks]
        out = np.zeros(total_dim, dtype=np.complex128)
        for idx_bra, items in enumerate(by_bra):
            if not items:
                continue
            s, e, mb, hb, wb = pack_specs[idx_bra]
            acc = out[s:e].reshape(mb, hb, wb)
            for l_idx, R_T, op_kind, op_data in items:
                prod = l_res[l_idx] @ R_T
                if op_kind == "I":
                    acc += prod
                elif op_kind == "diag2":
                    acc += op_data * prod
                else:
                    acc += (op_data @ prod.reshape(prod.shape[0], hb * wb)).reshape(mb, hb, wb)
        return out

    return matvec, total_dim


def _precompute_1site_fast_ops(
    spec: SchwingerModelSpec,
    Wj: list,
    L_j: dict[tuple[int, int], np.ndarray],
    R_j1: dict[tuple[int, int], np.ndarray],
    keys: list[tuple[int, int]],
    shapes: list[tuple[int, int]],
    j: int,
) -> tuple[callable, int]:
    key_to_idx = {k: i for i, k in enumerate(keys)}
    offsets = []
    pos = 0
    for h, w in shapes:
        sz = h * w
        offsets.append((pos, pos + sz, h, w))
        pos += sz
    total_dim = pos

    L_by_w: list[dict[int, np.ndarray]] = [{} for _ in range(spec.DW)]
    for (wL, qk), mat in L_j.items():
        L_by_w[wL][qk] = mat
    R_by_w: list[dict[int, np.ndarray]] = [{} for _ in range(spec.DW)]
    for (wR, qk), mat in R_j1.items():
        R_by_w[wR][qk] = mat

    l_tasks = []
    l_cache_map: dict[tuple[int, int], int] = {}
    by_bra: list[list[tuple[int, np.ndarray, float]]] = [[] for _ in range(len(keys))]
    dq_j = spec.dq[j]
    mpo_dq = spec.mpo_dq

    for wL, wR, kind, payload in Wj:
        Lw = L_by_w[wL]
        Rw = R_by_w[wR]
        if not Lw or not Rw:
            continue
        dqL = mpo_dq[wL]
        if kind == "I":
            ops = [(s, s, 1.0) for s in range(spec.d)]
        elif kind == "diag":
            ops = [(s, s, float(payload[s])) for s in range(spec.d) if payload[s] != 0.0]
        else:
            ops = payload
        for sb, sk, coeff in ops:
            for idx_ket, (q_ket_L, k1) in enumerate(keys):
                if k1 != sk:
                    continue
                L_blk = Lw.get(q_ket_L)
                if L_blk is None:
                    continue
                R_blk = Rw.get(q_ket_L + dq_j[sk])
                if R_blk is None:
                    continue
                idx_bra = key_to_idx.get((q_ket_L + dqL, sb))
                if idx_bra is None:
                    continue
                lk = (idx_ket, wL)
                l_idx = l_cache_map.get(lk)
                if l_idx is None:
                    l_idx = len(l_tasks)
                    l_cache_map[lk] = l_idx
                    l_tasks.append((idx_ket, L_blk))
                by_bra[idx_bra].append((l_idx, R_blk.T, coeff))

    def matvec(vec: np.ndarray) -> np.ndarray:
        views = [vec[s:e].reshape(h, w) for (s, e, h, w) in offsets]
        l_res = [L_blk @ views[idx_ket] for idx_ket, L_blk in l_tasks]
        out = np.zeros(total_dim, dtype=np.complex128)
        for idx_bra, items in enumerate(by_bra):
            if not items:
                continue
            s, e, h, w = offsets[idx_bra]
            acc = out[s:e].reshape(h, w)
            for l_idx, R_T, coeff in items:
                if coeff == 1.0:
                    acc += l_res[l_idx] @ R_T
                else:
                    acc += coeff * (l_res[l_idx] @ R_T)
        return out

    return matvec, total_dim


def form_2site_tensor(
    spec: SchwingerModelSpec,
    Aj: dict[tuple[int, int], np.ndarray],
    Aj1: dict[tuple[int, int], np.ndarray],
    j: int,
) -> tuple[list[tuple[int, int, int, int]], list[tuple[int, int]], np.ndarray]:
    """Contract A[j] and A[j+1] sorted by (qL, qR, s1, s2) for zero-copy batching."""
    aj1_by_qM: dict[int, list[tuple[int, np.ndarray]]] = {}
    for (qM, s2), mat2 in Aj1.items():
        aj1_by_qM.setdefault(qM, []).append((s2, mat2))

    dq_j = spec.dq[j]
    dq_j1 = spec.dq[j + 1]
    blocks: dict[tuple[int, int, int, int], np.ndarray] = {}
    for (qL, s1), mat1 in Aj.items():
        qM = qL + dq_j[s1]
        for s2, mat2 in aj1_by_qM.get(qM, ()):
            qR = qM + dq_j1[s2]
            key4 = (qL, s1, s2, qR)
            prod = mat1 @ mat2
            if key4 in blocks:
                blocks[key4] = blocks[key4] + prod
            else:
                blocks[key4] = prod

    # Sort by (qL, qR, s1, s2) so each (qL, qR) is contiguous in vec!
    keys = sorted(blocks.keys(), key=lambda k: (k[0], k[3], k[1], k[2]))
    shapes = [blocks[k].shape for k in keys]
    vec = np.concatenate([blocks[k].ravel() for k in keys]) if keys else np.zeros(0, dtype=np.complex128)
    return keys, shapes, vec


def split_2site_tensor(
    spec: SchwingerModelSpec,
    keys: list[tuple[int, int, int, int]],
    shapes: list[tuple[int, int]],
    vec: np.ndarray,
    j: int,
    chi_max: int,
    direction: str,
    cutoff: float = 1e-12,
) -> tuple[dict, dict, float, np.ndarray]:
    dq_j = spec.dq[j]
    by_qM: dict[int, dict[str, dict]] = {}
    pos = 0
    for (qL, s1, s2, qR), (h, w) in zip(keys, shapes):
        blk = vec[pos : pos + h * w].reshape(h, w)
        pos += h * w
        qM = qL + dq_j[s1]
        entry = by_qM.setdefault(qM, {"left": {}, "right": {}, "mats": {}})
        entry["left"][(qL, s1)] = h
        entry["right"][(s2, qR)] = w
        entry["mats"][((qL, s1), (s2, qR))] = blk

    svds = []
    for qM, info in by_qM.items():
        l_keys = sorted(info["left"].keys())
        r_keys = sorted(info["right"].keys())
        row_offs = []
        rpos = 0
        for lk in l_keys:
            h = info["left"][lk]
            row_offs.append((lk, rpos, rpos + h))
            rpos += h
        col_offs = []
        cpos = 0
        for rk in r_keys:
            w = info["right"][rk]
            col_offs.append((rk, cpos, cpos + w))
            cpos += w
        mat = np.zeros((rpos, cpos), dtype=np.complex128)
        for lk, rs, re in row_offs:
            for rk, cs, ce in col_offs:
                b = info["mats"].get((lk, rk))
                if b is not None:
                    mat[rs:re, cs:ce] = b
        U, S, Vh = np.linalg.svd(mat, full_matrices=False)
        svds.append((qM, row_offs, col_offs, U, S, Vh))

    if not svds:
        raise RuntimeError("Empty 2-site tensor during split")

    flat_s = np.concatenate([x[4] for x in svds])
    total_w = float(np.sum(flat_s ** 2))
    order = np.argsort(flat_s)[::-1]
    keep_mask_global = np.zeros(len(flat_s), dtype=bool)
    valid_idx = [int(idx) for idx in order if flat_s[idx] > cutoff]
    if not valid_idx:
        valid_idx = [int(order[0])]
    keep_mask_global[valid_idx[:chi_max]] = True

    kept_s = flat_s[keep_mask_global]
    kept_w = float(np.sum(kept_s ** 2))
    trunc_err = max(0.0, 1.0 - kept_w / total_w) if total_w > 0 else 0.0
    norm_factor = math.sqrt(kept_w) if kept_w > 0 else 1.0

    Aj: dict[tuple[int, int], np.ndarray] = {}
    Aj1: dict[tuple[int, int], np.ndarray] = {}
    s_off = 0
    for qM, row_offs, col_offs, U, S, Vh in svds:
        n_s = len(S)
        km = keep_mask_global[s_off : s_off + n_s]
        s_off += n_s
        if not np.any(km):
            continue
        Uk = U[:, km]
        Sk = S[km] / norm_factor
        Vhk = Vh[km, :]
        if direction == "right":
            R_mat = Sk[:, None] * Vhk
            for (qL, s1), rs, re in row_offs:
                Aj[(qL, s1)] = Uk[rs:re, :].copy()
            for (s2, qR), cs, ce in col_offs:
                Aj1[(qM, s2)] = R_mat[:, cs:ce].copy()
        else:
            L_mat = Uk * Sk[None, :]
            for (qL, s1), rs, re in row_offs:
                Aj[(qL, s1)] = L_mat[rs:re, :].copy()
            for (s2, qR), cs, ce in col_offs:
                Aj1[(qM, s2)] = Vhk[:, cs:ce].copy()

    return Aj, Aj1, trunc_err, kept_s / norm_factor


# ---------------------------------------------------------------------------
# Lanczos Matrix Exponential (2TDVP) and Ground-State Solver (2DMRG)
# ---------------------------------------------------------------------------

def lanczos_expm_multiply(
    matvec: callable,
    v0: np.ndarray,
    dt_complex: complex,
    max_iter: int = 18,
    tol: float = 1e-11,
) -> np.ndarray:
    vnorm = float(np.linalg.norm(v0))
    if vnorm == 0.0 or len(v0) == 0:
        return v0.copy()

    dim = len(v0)
    m_cap = min(max_iter, dim)
    Q = np.zeros((m_cap, dim), dtype=np.complex128)
    alphas = np.zeros(m_cap, dtype=float)
    betas = np.zeros(m_cap, dtype=float)

    Q[0] = v0 / vnorm
    m_used = m_cap
    for k in range(m_cap):
        w = matvec(Q[k])
        if k > 0:
            w = w - betas[k - 1] * Q[k - 1]
        alpha = float(np.real(np.vdot(Q[k], w)))
        alphas[k] = alpha
        w = w - alpha * Q[k]
        overlaps = Q[: k + 1].conj() @ w
        w = w - overlaps @ Q[: k + 1]
        if k + 1 < m_cap:
            beta = float(np.linalg.norm(w))
            betas[k] = beta
            if beta < 1e-13:
                m_used = k + 1
                break
            Q[k + 1] = w / beta
            if k >= 4 and (k % 2 == 0 or k >= 8):
                T_k = np.diag(alphas[: k + 1]) + np.diag(betas[:k], 1) + np.diag(betas[:k], -1)
                ev, evec = np.linalg.eigh(T_k)
                c = evec @ (np.exp(dt_complex * ev) * evec[0, :].conj())
                if abs(c[-1]) * beta < tol:
                    return vnorm * (c @ Q[: k + 1])

    T = np.diag(alphas[:m_used])
    if m_used > 1:
        T = T + np.diag(betas[: m_used - 1], 1) + np.diag(betas[: m_used - 1], -1)
    ev, evec = np.linalg.eigh(T)
    c = evec @ (np.exp(dt_complex * ev) * evec[0, :].conj())
    return vnorm * (c @ Q[:m_used])


def solve_lowest_eig(
    matvec: callable,
    v_init: np.ndarray,
    dim: int,
    max_iter: int = 35,
) -> tuple[float, np.ndarray]:
    if dim <= 64:
        H_dense = np.column_stack([matvec(np.eye(dim, dtype=np.complex128)[:, c]) for c in range(dim)])
        H_dense = 0.5 * (H_dense + H_dense.conj().T)
        ev, evec = np.linalg.eigh(H_dense)
        return float(ev[0]), evec[:, 0].copy()

    def _lanczos_once(v_start: np.ndarray, steps: int) -> tuple[float, np.ndarray]:
        vn = float(np.linalg.norm(v_start))
        if vn == 0.0:
            v_start = np.ones(dim, dtype=np.complex128)
            vn = float(np.linalg.norm(v_start))
        m_cap = min(steps, dim)
        Q = np.zeros((m_cap, dim), dtype=np.complex128)
        alphas = np.zeros(m_cap, dtype=float)
        betas = np.zeros(m_cap, dtype=float)
        Q[0] = v_start / vn
        m_used = m_cap
        for k in range(m_cap):
            w = matvec(Q[k])
            if k > 0:
                w = w - betas[k - 1] * Q[k - 1]
            alpha = float(np.real(np.vdot(Q[k], w)))
            alphas[k] = alpha
            w = w - alpha * Q[k]
            overlaps = Q[: k + 1].conj() @ w
            w = w - overlaps @ Q[: k + 1]
            if k + 1 < m_cap:
                beta = float(np.linalg.norm(w))
                betas[k] = beta
                if beta < 1e-13:
                    m_used = k + 1
                    break
                Q[k + 1] = w / beta
        T = np.diag(alphas[:m_used])
        if m_used > 1:
            T = T + np.diag(betas[: m_used - 1], 1) + np.diag(betas[: m_used - 1], -1)
        ev, evec = np.linalg.eigh(T)
        vec = evec[:, 0] @ Q[:m_used]
        vec /= np.linalg.norm(vec)
        return float(ev[0]), vec

    v = v_init.copy()
    E, v = _lanczos_once(v, max_iter)
    for _ in range(3):
        r = matvec(v) - E * v
        if float(np.linalg.norm(r)) < 1e-10:
            break
        E, v = _lanczos_once(v, max_iter)
    return E, v


# ---------------------------------------------------------------------------
# 2-Site DMRG (Ground State & First Excited State |pi^0>)
# ---------------------------------------------------------------------------

def _update_P_L(spec: SchwingerModelSpec, P_prev: dict[int, np.ndarray], A_psi: dict, A_ref: dict, k: int) -> dict[int, np.ndarray]:
    P_next: dict[int, np.ndarray] = {}
    dq_k = spec.dq[k]
    for (qL, s), blk_psi in A_psi.items():
        blk_ref = A_ref.get((qL, s))
        if blk_ref is None:
            continue
        P_blk = P_prev.get(qL)
        if P_blk is None:
            continue
        qR = qL + dq_k[s]
        term = blk_psi.conj().T @ (P_blk @ blk_ref)
        P_next[qR] = P_next[qR] + term if qR in P_next else term
    return P_next


def _update_P_R(spec: SchwingerModelSpec, P_next: dict[int, np.ndarray], A_psi: dict, A_ref: dict, k: int) -> dict[int, np.ndarray]:
    P_prev: dict[int, np.ndarray] = {}
    dq_k = spec.dq[k]
    for (qL, s), blk_psi in A_psi.items():
        blk_ref = A_ref.get((qL, s))
        if blk_ref is None:
            continue
        P_blk = P_next.get(qL + dq_k[s])
        if P_blk is None:
            continue
        term = blk_psi.conj() @ (P_blk @ blk_ref.T)
        P_prev[qL] = P_prev[qL] + term if qL in P_prev else term
    return P_prev


def _build_2site_overlap_vec(
    spec: SchwingerModelSpec,
    P_L_j: dict[int, np.ndarray],
    A0_j: dict,
    A0_j1: dict,
    P_R_j2: dict[int, np.ndarray],
    keys: list[tuple[int, int, int, int]],
    shapes: list[tuple[int, int]],
    j: int,
) -> np.ndarray:
    dq_j = spec.dq[j]
    v_parts = []
    for (qL, s1, s2, qR), (h, w) in zip(keys, shapes):
        PL = P_L_j.get(qL)
        A1 = A0_j.get((qL, s1))
        A2 = A0_j1.get((qL + dq_j[s1], s2))
        PR = P_R_j2.get(qR)
        if PL is None or A1 is None or A2 is None or PR is None:
            v_parts.append(np.zeros(h * w, dtype=np.complex128))
        else:
            v_parts.append(((PL @ (A1 @ A2)) @ PR.T).ravel())
    return np.concatenate(v_parts) if v_parts else np.zeros(0, dtype=np.complex128)


def run_2dmrg(
    spec: SchwingerModelSpec,
    chi_max: int,
    n_sweeps: int = 6,
    ortho_mps: list[dict] | None = None,
    ortho_weight: float = 30.0,
    seed: int = 0,
) -> tuple[list[dict], float, float]:
    mpo = spec.build_mpo(0.0, 0.0, include_kinetic=True)
    w2_mpo = spec.precompute_2site_mpos(mpo)
    mps = init_random_q0_mps(spec, seed=seed)
    N = spec.N

    L_envs: list[dict] = [None] * (N + 1)
    L_envs[0] = init_L0(spec)
    R_envs = build_all_R_envs(spec, mps, mpo)

    P_L = P_R = None
    if ortho_mps is not None:
        P_L = [None] * (N + 1)
        P_L[0] = {0: np.ones((1, 1), dtype=np.complex128)}
        P_R = [None] * (N + 1)
        P_R[N] = {0: np.ones((1, 1), dtype=np.complex128)}
        for k in range(N - 1, -1, -1):
            P_R[k] = _update_P_R(spec, P_R[k + 1], mps[k], ortho_mps[k], k)

    E_last = 0.0
    max_trunc = 0.0
    for sweep in range(n_sweeps):
        chi_cur = min(chi_max, max(16, chi_max // 2)) if sweep == 0 and chi_max > 32 else chi_max
        max_trunc = 0.0
        for j in range(N - 1):
            keys, shapes, vec = form_2site_tensor(spec, mps[j], mps[j + 1], j)
            matvec, dim = _precompute_2site_fast_ops(
                spec, w2_mpo[j], L_envs[j], R_envs[j + 2], keys, shapes
            )
            if ortho_mps is not None:
                v0 = _build_2site_overlap_vec(
                    spec, P_L[j], ortho_mps[j], ortho_mps[j + 1], P_R[j + 2], keys, shapes, j
                )
                def mv_proj(x, _mv=matvec, _v0=v0):
                    return _mv(x) + ortho_weight * _v0 * np.vdot(_v0, x)
                E_last, vec_opt = solve_lowest_eig(mv_proj, vec, dim)
            else:
                E_last, vec_opt = solve_lowest_eig(matvec, vec, dim)

            Aj, Aj1, tr, _ = split_2site_tensor(spec, keys, shapes, vec_opt, j, chi_cur, "right")
            mps[j], mps[j + 1] = Aj, Aj1
            max_trunc = max(max_trunc, tr)
            L_envs[j + 1] = update_L_env(spec, L_envs[j], mps[j], mpo[j], j)
            if ortho_mps is not None:
                P_L[j + 1] = _update_P_L(spec, P_L[j], mps[j], ortho_mps[j], j)

        for j in range(N - 2, -1, -1):
            keys, shapes, vec = form_2site_tensor(spec, mps[j], mps[j + 1], j)
            matvec, dim = _precompute_2site_fast_ops(
                spec, w2_mpo[j], L_envs[j], R_envs[j + 2], keys, shapes
            )
            if ortho_mps is not None:
                v0 = _build_2site_overlap_vec(
                    spec, P_L[j], ortho_mps[j], ortho_mps[j + 1], P_R[j + 2], keys, shapes, j
                )
                def mv_proj(x, _mv=matvec, _v0=v0):
                    return _mv(x) + ortho_weight * _v0 * np.vdot(_v0, x)
                E_last, vec_opt = solve_lowest_eig(mv_proj, vec, dim)
            else:
                E_last, vec_opt = solve_lowest_eig(matvec, vec, dim)

            Aj, Aj1, tr, _ = split_2site_tensor(spec, keys, shapes, vec_opt, j, chi_cur, "left")
            mps[j], mps[j + 1] = Aj, Aj1
            max_trunc = max(max_trunc, tr)
            R_envs[j + 1] = update_R_env(spec, R_envs[j + 2], mps[j + 1], mpo[j + 1], j + 1)
            if ortho_mps is not None:
                P_R[j + 1] = _update_P_R(spec, P_R[j + 2], mps[j + 1], ortho_mps[j + 1], j + 1)

    return mps, E_last, max_trunc


# ---------------------------------------------------------------------------
# Observables on MPS
# ---------------------------------------------------------------------------

def mps_inner(spec: SchwingerModelSpec, mps_bra: list[dict], mps_ket: list[dict]) -> complex:
    cur = {0: np.ones((1, 1), dtype=np.complex128)}
    for k in range(spec.N):
        nxt: dict[int, np.ndarray] = {}
        dq_k = spec.dq[k]
        for (qL, s), blk_ket in mps_ket[k].items():
            blk_bra = mps_bra[k].get((qL, s))
            if blk_bra is None:
                continue
            c = cur.get(qL)
            if c is None:
                continue
            qR = qL + dq_k[s]
            term = blk_bra.conj().T @ (c @ blk_ket)
            nxt[qR] = nxt[qR] + term if qR in nxt else term
        cur = nxt
    blk0 = cur.get(0)
    return complex(blk0[0, 0]) if blk0 is not None else 0j


def mps_ud_parity(spec: SchwingerModelSpec, mps: list[dict]) -> float:
    if spec.nf != 2:
        return 1.0
    flipped = []
    for k in range(spec.N):
        blk = {}
        for (qL, s), mat in mps[k].items():
            qu, qd = _unpack_qn(qL)
            blk[(_pack_qn(qd, qu), spec.p_ud_perm[s])] = mat
        flipped.append(blk)
    return float(np.real(mps_inner(spec, mps, flipped)))


def mps_copy(mps: list[dict]) -> list[dict]:
    return [{k: v.copy() for k, v in site.items()} for site in mps]


def mps_expect_mpo(spec: SchwingerModelSpec, mps: list[dict], mpo: list[list]) -> float:
    L = init_L0(spec)
    for k in range(spec.N):
        L = update_L_env(spec, L, mps[k], mpo[k], k)
    blk = L.get((1, 0))
    return float(np.real(blk[0, 0])) if blk is not None else 0.0


def mps_expect_npairs(spec: SchwingerModelSpec, mps_right_canon_0: list[dict]) -> float:
    rho = {0: np.ones((1, 1), dtype=np.complex128)}
    total = 0.0
    for k in range(spec.N):
        nxt: dict[int, np.ndarray] = {}
        dq_k = spec.dq[k]
        np_k = spec.npairs_term[k]
        for (qL, s), A_mat in mps_right_canon_0[k].items():
            r_blk = rho.get(qL)
            if r_blk is None:
                continue
            qR = qL + dq_k[s]
            term = A_mat.conj().T @ (r_blk @ A_mat)
            w = float(np_k[s])
            if w != 0.0:
                total += w * float(np.real(np.trace(term)))
            nxt[qR] = nxt[qR] + term if qR in nxt else term
        rho = nxt
    return total


def mps_middle_bond_metrics(spec: SchwingerModelSpec, mps: list[dict]) -> tuple[float, float, float]:
    N = spec.N
    half = N // 2
    work = mps_copy(mps)
    for k in range(half - 1):
        left_canon_site(spec, work, k)
    dq_hm1 = spec.dq[half - 1]
    by_qR: dict[int, list[np.ndarray]] = {}
    for (qL, s), mat in work[half - 1].items():
        qR = qL + dq_hm1[s]
        by_qR.setdefault(qR, []).append(mat)

    s2_all = []
    qtot2 = 0.0
    qiso2 = 0.0
    for qR, mats in by_qR.items():
        sv = np.linalg.svd(np.vstack(mats), compute_uv=False)
        s2 = sv ** 2
        s2_all.append(s2)
        w = float(np.sum(s2))
        if spec.nf == 1:
            qtot2 += w * (qR ** 2)
        else:
            qu, qd = _unpack_qn(qR)
            qtot2 += w * ((qu + qd) ** 2)
            qiso2 += w * ((qu - qd) ** 2)

    p = np.concatenate(s2_all)
    tot_p = float(np.sum(p))
    if tot_p > 0:
        p = p / tot_p
        qtot2 /= tot_p
        qiso2 /= tot_p
    p = p[p > 1e-14]
    sh = float(-np.sum(p * np.log2(p)))
    return sh, qtot2, qiso2


# ---------------------------------------------------------------------------
# Symmetric 2-Site TDVP Time Evolution
# ---------------------------------------------------------------------------

def _evolve_2site_step(
    spec: SchwingerModelSpec,
    mps: list[dict],
    mpo: list[list],
    w2_mpo: list[list],
    L_envs: list[dict],
    R_envs: list[dict],
    dt: float,
    chi_max: int,
) -> float:
    N = spec.N
    tau = 0.5 * dt
    max_trunc = 0.0

    for j in range(N - 1):
        keys, shapes, vec = form_2site_tensor(spec, mps[j], mps[j + 1], j)
        mv2, _ = _precompute_2site_fast_ops(
            spec, w2_mpo[j], L_envs[j], R_envs[j + 2], keys, shapes
        )
        vec_ev = lanczos_expm_multiply(mv2, vec, -1j * tau)
        Aj, Aj1, tr, _ = split_2site_tensor(spec, keys, shapes, vec_ev, j, chi_max, "right")
        mps[j], mps[j + 1] = Aj, Aj1
        max_trunc = max(max_trunc, tr)
        L_envs[j + 1] = update_L_env(spec, L_envs[j], mps[j], mpo[j], j)

        if j < N - 2:
            k1 = j + 1
            keys1 = sorted(mps[k1].keys())
            shapes1 = [mps[k1][k].shape for k in keys1]
            vec1 = np.concatenate([mps[k1][k].ravel() for k in keys1])
            mv1, _ = _precompute_1site_fast_ops(
                spec, mpo[k1], L_envs[k1], R_envs[k1 + 1], keys1, shapes1, k1
            )
            vec1_ev = lanczos_expm_multiply(mv1, vec1, +1j * tau)
            pos = 0
            for k, (h, w) in zip(keys1, shapes1):
                mps[k1][k] = vec1_ev[pos : pos + h * w].reshape(h, w).copy()
                pos += h * w

    for j in range(N - 2, -1, -1):
        keys, shapes, vec = form_2site_tensor(spec, mps[j], mps[j + 1], j)
        mv2, _ = _precompute_2site_fast_ops(
            spec, w2_mpo[j], L_envs[j], R_envs[j + 2], keys, shapes
        )
        vec_ev = lanczos_expm_multiply(mv2, vec, -1j * tau)
        Aj, Aj1, tr, _ = split_2site_tensor(spec, keys, shapes, vec_ev, j, chi_max, "left")
        mps[j], mps[j + 1] = Aj, Aj1
        max_trunc = max(max_trunc, tr)
        R_envs[j + 1] = update_R_env(spec, R_envs[j + 2], mps[j + 1], mpo[j + 1], j + 1)

        if j > 0:
            keys1 = sorted(mps[j].keys())
            shapes1 = [mps[j][k].shape for k in keys1]
            vec1 = np.concatenate([mps[j][k].ravel() for k in keys1])
            mv1, _ = _precompute_1site_fast_ops(
                spec, mpo[j], L_envs[j], R_envs[j + 1], keys1, shapes1, j
            )
            vec1_ev = lanczos_expm_multiply(mv1, vec1, +1j * tau)
            pos = 0
            for k, (h, w) in zip(keys1, shapes1):
                mps[j][k] = vec1_ev[pos : pos + h * w].reshape(h, w).copy()
                pos += h * w

    nrm = mps_norm_center(mps[0])
    if abs(nrm - 1.0) > 1e-12:
        for k in mps[0]:
            mps[0][k] /= nrm
    return max_trunc


def fit_loschmidt_alpha(Ms: np.ndarray, Ls: np.ndarray) -> tuple[float, float]:
    y = np.log2(np.clip(Ls, 1e-15, None))
    alpha_1 = float(-np.dot(Ms, y) / np.dot(Ms, Ms))
    y_pred1 = -alpha_1 * Ms
    ss_tot = float(np.sum((y - np.mean(y)) ** 2))
    r2_1 = 1.0 - float(np.sum((y - y_pred1) ** 2)) / ss_tot if ss_tot > 0 else 1.0
    return alpha_1, r2_1


def max_revival_jump(Ls: list[float]) -> float:
    return max((Ls[i] - Ls[i - 1] for i in range(1, len(Ls))), default=0.0)


def run_mps_protocol(
    spec: SchwingerModelSpec,
    psi0: list[dict],
    pi0: list[dict] | None,
    mode: str,
    th_max: float,
    T: float,
    steps: int,
    n_cycles: int,
    chi_max: int,
    substeps: int = 1,
) -> dict:
    mpo_el0 = spec.build_mpo(0.0, 0.0, include_kinetic=False)
    vac_pairs = mps_expect_npairs(spec, psi0)
    vac_el = mps_expect_mpo(spec, psi0, mpo_el0)
    _, vac_q2, vac_qi2 = mps_middle_bond_metrics(spec, psi0)

    mpo_fwd = []
    w2_fwd = []
    for s in range(steps):
        th = th_max * (s + 0.5) / steps
        mpo_s = spec.build_mpo(0.0, th, True) if mode == "iv" else spec.build_mpo(th, 0.0, True)
        mpo_fwd.append(mpo_s)
        w2_fwd.append(spec.precompute_2site_mpos(mpo_s))

    psi = mps_copy(psi0)
    L_envs: list[dict] = [None] * (spec.N + 1)
    L_envs[0] = init_L0(spec)
    dt_sub = (T / steps) / substeps
    max_trunc = 0.0
    rows = []

    for M in range(1, n_cycles + 1):
        for s in range(steps):
            mpo_s, w2_s = mpo_fwd[s], w2_fwd[s]
            R_envs = build_all_R_envs(spec, psi, mpo_s)
            for _ in range(substeps):
                tr = _evolve_2site_step(spec, psi, mpo_s, w2_s, L_envs, R_envs, dt_sub, chi_max)
                max_trunc = max(max_trunc, tr)
        for s in range(steps - 1, -1, -1):
            mpo_s, w2_s = mpo_fwd[s], w2_fwd[s]
            R_envs = build_all_R_envs(spec, psi, mpo_s)
            for _ in range(substeps):
                tr = _evolve_2site_step(spec, psi, mpo_s, w2_s, L_envs, R_envs, dt_sub, chi_max)
                max_trunc = max(max_trunc, tr)

        L_e = float(abs(mps_inner(spec, psi0, psi)) ** 2)
        dp = mps_expect_npairs(spec, psi) - vac_pairs
        d_el = mps_expect_mpo(spec, psi, mpo_el0) - vac_el
        sh, q2, qi2 = mps_middle_bond_metrics(spec, psi)
        row = {
            "M": M,
            "L": L_e,
            "Sh": sh,
            "dN_pairs": dp,
            "dE_el": d_el,
            "el_per_pair": d_el / dp if abs(dp) > 1e-7 else float("nan"),
            "dq_tot2": q2 - vac_q2,
            "dq_iso2": qi2 - vac_qi2,
            "p_pi0": float(abs(mps_inner(spec, pi0, psi)) ** 2) if pi0 is not None else 0.0,
        }
        rows.append(row)

    Ms = np.array([r["M"] for r in rows], dtype=float)
    Ls = [r["L"] for r in rows]
    alpha, r2 = fit_loschmidt_alpha(Ms, np.array(Ls, dtype=float))
    return {
        "rows": rows,
        "alpha": alpha,
        "r2": r2,
        "revival_jump": max_revival_jump(Ls),
        "max_trunc": max_trunc,
    }


def interior_lw(N: int, kind: str = "interior") -> np.ndarray:
    if kind == "global":
        return np.ones(N - 1, dtype=float)
    lw = np.ones(N - 1, dtype=float)
    lw[0] = 0.0
    lw[-1] = 0.0
    return lw


# ---------------------------------------------------------------------------
# Parallel Workers & Benchmark Stages
# ---------------------------------------------------------------------------

def _c0_worker(args: tuple) -> dict:
    label, N, nf, mode, th_max, T, steps, substeps, chi = args
    t0 = time.time()
    lw = interior_lw(N, "interior")
    ed_ops = ed_build_system(N, nf, lw=lw)
    ed_out = ed_run_cycles(ed_ops, mode, th_max, T, steps, 5, nf)

    spec = SchwingerModelSpec(N, nf, lw=lw)
    psi0, E0_mps, _ = run_2dmrg(spec, chi_max=chi, n_sweeps=6)
    pi0 = None
    E1_mps = float("nan")
    pud = 0.0
    if nf == 2:
        pi0, E1_mps, _ = run_2dmrg(spec, chi_max=chi, n_sweeps=6, ortho_mps=psi0, seed=7)
        pud = mps_ud_parity(spec, pi0)

    mps_out = run_mps_protocol(spec, psi0, pi0, mode, th_max, T, steps, 5, chi, substeps=substeps)

    err_E0 = abs(E0_mps - ed_out["E0"])
    err_E1 = abs(E1_mps - ed_out["E1"]) if nf == 2 else 0.0
    err_L = max(abs(a["L"] - b["L"]) for a, b in zip(mps_out["rows"], ed_out["rows"]))
    err_dp = max(abs(a["dN_pairs"] - b["dN_pairs"]) for a, b in zip(mps_out["rows"], ed_out["rows"]))
    err_sh = max(abs(a["Sh"] - b["Sh"]) for a, b in zip(mps_out["rows"], ed_out["rows"]))
    err_ep = max(
        abs(a["el_per_pair"] - b["el_per_pair"])
        for a, b in zip(mps_out["rows"], ed_out["rows"])
        if not (math.isnan(a["el_per_pair"]) or math.isnan(b["el_per_pair"]))
    )
    err_pi0 = max(abs(a["p_pi0"] - b["p_pi0"]) for a, b in zip(mps_out["rows"], ed_out["rows"]))
    return {
        "label": label,
        "err_E0": err_E0, "err_E1": err_E1, "pud": pud,
        "err_L": err_L, "err_dp": err_dp, "err_sh": err_sh, "err_ep": err_ep, "err_pi0": err_pi0,
        "mps_out": mps_out, "ed_out": ed_out,
        "elapsed": time.time() - t0,
    }


def run_stage_c0(workers: int = 6) -> dict:
    print("=" * 96)
    print("STAGE C0: POSITIVE CONTROL — MPS/2DMRG/2TDVP vs EXACT ED (N=6, N=8)")
    print("=" * 96)
    c0_cases = [
        ("Nf2 N=6 IV th=1.25pi L3 T=8", 6, 2, "iv", 1.25 * math.pi, 8.0, 40, 1, 64),
        ("Nf2 N=8 IV th=1.00pi L5 T=15", 8, 2, "iv", 1.00 * math.pi, 15.0, 40, 1, 96),
        ("Nf2 N=8 IV th=1.25pi L5 T=8", 8, 2, "iv", 1.25 * math.pi, 8.0, 40, 1, 96),
        ("Nf2 N=8 IV th=1.50pi L5 T=8", 8, 2, "iv", 1.50 * math.pi, 8.0, 40, 1, 96),
        ("Nf2 N=8 IS th=2.00pi L5 T=15", 8, 2, "is", 2.00 * math.pi, 15.0, 40, 1, 96),
        ("Nf1 N=8 IS th=2.00pi L5 T=15", 8, 1, "is", 2.00 * math.pi, 15.0, 40, 1, 64),
    ]
    max_errs = {"E0": 0.0, "E1": 0.0, "L": 0.0, "el_per_pair": 0.0, "Sh": 0.0, "dN_pairs": 0.0, "p_pi0": 0.0}
    results = []
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(c0_cases))) as ex:
        for res in ex.map(_c0_worker, c0_cases):
            for k, rk in [("E0", "err_E0"), ("E1", "err_E1"), ("L", "err_L"), ("dN_pairs", "err_dp"), ("Sh", "err_sh"), ("el_per_pair", "err_ep"), ("p_pi0", "err_pi0")]:
                max_errs[k] = max(max_errs[k], res[rk])
            mps_out, ed_out = res["mps_out"], res["ed_out"]
            r1, r5 = mps_out["rows"][0], mps_out["rows"][-1]
            ed1, ed5 = ed_out["rows"][0], ed_out["rows"][-1]
            print(
                f"  {res['label']:<30} | dE0={res['err_E0']:.1e} dE1={res['err_E1']:.1e} p_ud={res['pud']:+.3f} | "
                f"max|dL|={res['err_L']:.2e} max|d(el/p)|={res['err_ep']:.2e} max|dSh|={res['err_sh']:.2e} | "
                f"R2={mps_out['r2']:+.4f} el/p=({r1['el_per_pair']:.4f}..{r5['el_per_pair']:.4f} vs "
                f"ED {ed1['el_per_pair']:.4f}..{ed5['el_per_pair']:.4f}) [{res['elapsed']:.1f}s]"
            )
            results.append({k: res[k] for k in ("label", "err_E0", "err_E1", "err_L", "err_ep", "err_sh", "err_dp", "err_pi0")})

    print(f"  -> C0 MAX ABS ERRORS: { {k: f'{v:.2e}' for k, v in max_errs.items()} }")
    return {"max_errs": max_errs, "cases": results}


def _chi_worker(args: tuple) -> dict:
    N, th_max, T, steps, substeps, chi = args
    t0 = time.time()
    lw = interior_lw(N, "interior")
    spec = SchwingerModelSpec(N, 2, lw=lw)
    psi0, E0, _ = run_2dmrg(spec, chi_max=chi, n_sweeps=6)
    out = run_mps_protocol(spec, psi0, None, "iv", th_max, T, steps, 5, chi, substeps=substeps)
    return {
        "N": N, "th_max": th_max, "T": T, "chi": chi, "E0": E0, "out": out,
        "elapsed": time.time() - t0,
    }


def run_stage_chi(workers: int = 8) -> list[dict]:
    print("\n" + "=" * 96)
    print("STAGE CHI: BOND-DIMENSION CONVERGENCE (N=12, 16, 20; chi in {32, 64, 128})")
    print("=" * 96)
    tasks = []
    configs = [
        (12, 1.00 * math.pi, 15.0, 40, 1, [32, 64, 128]),
        (12, 1.25 * math.pi, 8.0, 40, 1, [32, 64, 128]),
        (16, 1.00 * math.pi, 15.0, 40, 1, [32, 64, 128]),
        (16, 1.25 * math.pi, 8.0, 40, 1, [32, 64, 128]),
        (20, 1.00 * math.pi, 15.0, 40, 1, [32, 64, 128]),
        (20, 1.25 * math.pi, 8.0, 40, 1, [32, 64, 128]),
    ]
    for N, th_max, T, steps, substeps, chis in configs:
        for chi in chis:
            tasks.append((N, th_max, T, steps, substeps, chi))

    with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(tasks))) as ex:
        raw = list(ex.map(_chi_worker, tasks))

    rows_out = []
    grouped: dict[tuple[int, float, float], list[dict]] = {}
    for item in raw:
        grouped.setdefault((item["N"], item["th_max"], item["T"]), []).append(item)

    for (N, th_max, T), items in grouped.items():
        items.sort(key=lambda x: x["chi"])
        prev = None
        for item in items:
            out = item["out"]
            r5 = out["rows"][-1]
            dL = dep = dsh = float("nan")
            if prev is not None:
                dL = max(abs(a["L"] - b["L"]) for a, b in zip(out["rows"], prev["rows"]))
                dep = abs(r5["el_per_pair"] - prev["rows"][-1]["el_per_pair"])
                dsh = abs(r5["Sh"] - prev["rows"][-1]["Sh"])
            print(
                f"  N={N:2d} th={th_max/math.pi:.2f}pi T={T:4.1f} chi={item['chi']:3d} | "
                f"E0={item['E0']:.7f} tr={out['max_trunc']:.2e} | "
                f"L5={r5['L']:.5f} el/p5={r5['el_per_pair']:.5f} Sh5={r5['Sh']:.4f} | "
                f"dL={dL:.2e} d(el/p)={dep:.2e} dSh={dsh:.2e} [{item['elapsed']:.1f}s]"
            )
            rows_out.append({
                "N": N, "th_pi": th_max / math.pi, "T": T, "chi": item["chi"],
                "E0": item["E0"], "max_trunc": out["max_trunc"],
                "L5": r5["L"], "el_p5": r5["el_per_pair"], "Sh5": r5["Sh"],
                "rev_jump": out["revival_jump"], "r2": out["r2"],
                "dL_vs_prev": dL, "dep_vs_prev": dep, "dsh_vs_prev": dsh,
            })
            prev = out
    return rows_out


def _summarize_out(out: dict, m_eval: int | None = None) -> dict:
    rows = out["rows"][:m_eval] if m_eval else out["rows"]
    r1, r_last = rows[0], rows[-1]
    Ls = [r["L"] for r in rows]
    Ms = np.array([r["M"] for r in rows], dtype=float)
    alpha, r2 = fit_loschmidt_alpha(Ms, np.array(Ls, dtype=float))
    return {
        "alpha": alpha,
        "r2": r2,
        "rev_jump": max_revival_jump(Ls),
        "Ls": Ls,
        "el_p1": r1["el_per_pair"],
        "el_p5": r_last["el_per_pair"],
        "dNp1": r1["dN_pairs"],
        "dNp5": r_last["dN_pairs"],
        "Sh5": r_last["Sh"],
        "dq_tot2_5": r_last["dq_tot2"],
        "dq_iso2_5": r_last["dq_iso2"],
        "p_pi0_max": max(r["p_pi0"] for r in rows),
        "max_trunc": out["max_trunc"],
    }


def _print_summary(label: str, out: dict) -> None:
    r1, r5 = out["rows"][0], out["rows"][-1]
    Ls_str = " ".join(f"{r['L']:.3f}" for r in out["rows"])
    print(
        f"  {label:<22} | alpha={out['alpha']:6.3f} R2={out['r2']:+6.3f} revJmp={out['revival_jump']:+6.3f} | "
        f"[{Ls_str}] | el/p=({r1['el_per_pair']:.3f},{r5['el_per_pair']:.3f}) dNp5={r5['dN_pairs']:+.3f} "
        f"Sh5={r5['Sh']:.3f} dq_iso/tot=({r5['dq_iso2']:+.3f}/{r5['dq_tot2']:+.3f}) p_pi0={max(r['p_pi0'] for r in out['rows']):.4f} "
        f"tr={out['max_trunc']:.1e}"
    )


def _scale_task_worker(args: tuple) -> tuple[str, int, dict]:
    tag, N, nf, lw_kind, mode, th_max, T, n_cycles, chi, psi0, pi0 = args
    t0 = time.time()
    lw = interior_lw(N, lw_kind)
    spec = SchwingerModelSpec(N, nf, lw=lw)
    out = run_mps_protocol(spec, psi0, pi0, mode, th_max, T, 40, n_cycles, chi, substeps=1)
    out["elapsed"] = time.time() - t0
    return tag, N, out


def run_stage_scale(chi_n20: int = 128, workers: int = 8) -> dict:
    print("\n" + "=" * 96)
    print("STAGE SCALE: N = 8, 12, 16, 20 SCALING (IV-flux, IS-flux, Nf=1 Control, Global Control)")
    print("=" * 96)

    Ns = [8, 12, 16, 20]
    chi_map = {8: 96, 12: 128, 16: 128, 20: chi_n20}

    # Compute ground & pi0 states per N
    states = {}
    for N in Ns:
        chi = chi_map[N]
        lw_int = interior_lw(N, "interior")
        spec2 = SchwingerModelSpec(N, 2, lw=lw_int)
        t0 = time.time()
        psi0_2, E0_2, _ = run_2dmrg(spec2, chi_max=chi, n_sweeps=6)
        pi0_2, E1_2, _ = run_2dmrg(spec2, chi_max=chi, n_sweeps=6, ortho_mps=psi0_2, seed=7)
        pud = mps_ud_parity(spec2, pi0_2)

        chi1 = min(96, chi)
        spec1 = SchwingerModelSpec(N, 1, lw=lw_int)
        psi0_1, E0_1, _ = run_2dmrg(spec1, chi_max=chi1, n_sweeps=6)
        states[N] = {"psi0_2": psi0_2, "pi0_2": pi0_2, "psi0_1": psi0_1, "E0_2": E0_2, "E1_2": E1_2, "pud": pud, "E0_1": E0_1}
        print(f"  [Prep N={N:2d} chi={chi}] E0_2={E0_2:.6f}, E_pi0={E1_2:.6f}, gap={E1_2-E0_2:.5f}, p_ud={pud:+.5f}, E0_1={E0_1:.6f} ({time.time()-t0:.1f}s)")

    tasks = []
    for N in Ns:
        chi = chi_map[N]
        chi1 = min(96, chi)
        st = states[N]
        tasks.append(("iv_mod", N, 2, "interior", "iv", 1.00 * math.pi, 15.0, 5, chi, st["psi0_2"], st["pi0_2"]))
        tasks.append(("iv_125", N, 2, "interior", "iv", 1.25 * math.pi, 8.0, 6, chi, st["psi0_2"], st["pi0_2"]))
        tasks.append(("iv_150", N, 2, "interior", "iv", 1.50 * math.pi, 8.0, 6, chi, st["psi0_2"], st["pi0_2"]))
        tasks.append(("iv_glb", N, 2, "global", "iv", 1.00 * math.pi, 15.0, 5, chi, st["psi0_2"], st["pi0_2"]))
        tasks.append(("is_int", N, 2, "interior", "is", 2.00 * math.pi, 15.0, 5, chi, st["psi0_2"], st["pi0_2"]))
        tasks.append(("nf1_int", N, 1, "interior", "is", 2.00 * math.pi, 15.0, 5, chi1, st["psi0_1"], None))

    # Theta linearity scan at N=16
    st16 = states[16]
    for th_frac in [0.50, 0.75, 1.25, 1.50]:
        tasks.append((f"th_{th_frac:.2f}", 16, 2, "interior", "iv", th_frac * math.pi, 15.0, 5, chi_map[16], st16["psi0_2"], st16["pi0_2"]))

    results_by_tag: dict[tuple[str, int], dict] = {}
    with concurrent.futures.ProcessPoolExecutor(max_workers=min(workers, len(tasks))) as ex:
        for tag, N, out in ex.map(_scale_task_worker, tasks):
            results_by_tag[(tag, N)] = out

    iv_moderate, iv_strong125, iv_strong150, iv_global, is_rows, nf1_rows = [], [], [], [], [], []
    for N in Ns:
        print(f"\n[N={N:2d} chi={chi_map[N]}]")
        for tag, lbl, lst, meval in [
            ("iv_mod", "IV-int th=1.00pi T=15", iv_moderate, None),
            ("iv_125", "IV-int th=1.25pi T=8 ", iv_strong125, 5),
            ("iv_150", "IV-int th=1.50pi T=8 ", iv_strong150, 5),
            ("iv_glb", "IV-glb th=1.00pi T=15", iv_global, None),
            ("is_int", "IS-int th=2.00pi T=15", is_rows, None),
            ("nf1_int", "Nf1-int th=2.0pi T=15", nf1_rows, None),
        ]:
            out = results_by_tag[(tag, N)]
            _print_summary(lbl, out)
            s = {"N": N, **_summarize_out(out, m_eval=meval)}
            if meval == 5:
                s["rev_jump_M6"] = out["revival_jump"]
            lst.append(s)

    theta_scan = []
    print("\n  [N=16 Theta Linearity Scan T=15, IV-int, M=1..5]:")
    for th_frac in [0.50, 0.75, 1.00, 1.25, 1.50]:
        o_th = results_by_tag[("iv_mod", 16)] if th_frac == 1.00 else results_by_tag[(f"th_{th_frac:.2f}", 16)]
        r1, r5 = o_th["rows"][0], o_th["rows"][-1]
        theta_scan.append({
            "th_pi": th_frac,
            "dNp1": r1["dN_pairs"],
            "dNp5": r5["dN_pairs"],
            "el_p1": r1["el_per_pair"],
            "el_p5": r5["el_per_pair"],
            "r2": o_th["r2"],
            "rev_jump": o_th["revival_jump"],
        })
        print(
            f"    th={th_frac:.2f}pi: dNp1={r1['dN_pairs']:.4f}, dNp5={r5['dN_pairs']:.4f}, "
            f"el/p5={r5['el_per_pair']:.4f}, R2={o_th['r2']:+.4f}, revJmp={o_th['revival_jump']:+.4f}"
        )

    print("\n" + "-" * 96)
    print("CONTINUUM / THERMODYNAMIC EXTRAPOLATION (y = a + b / N):")
    for name, dataset, key in [
        ("IV-int (th=1.00pi, T=15) el/p5", iv_moderate, "el_p5"),
        ("IV-int (th=1.00pi, T=15) el/p1", iv_moderate, "el_p1"),
        ("IV-glb (th=1.00pi, T=15) el/p5", iv_global, "el_p5"),
        ("IS-int (th=2.00pi, T=15) el/p5", is_rows, "el_p5"),
        ("Nf1-int (th=2.00pi, T=15) el/p5", nf1_rows, "el_p5"),
    ]:
        xs = np.array([1.0 / d["N"] for d in dataset], dtype=float)
        ys = np.array([d[key] for d in dataset], dtype=float)
        slope, intercept = np.polyfit(xs, ys, 1)
        y_hat = intercept + slope * xs
        ss_tot = float(np.sum((ys - np.mean(ys)) ** 2))
        r2_fit = 1.0 - float(np.sum((ys - y_hat) ** 2)) / ss_tot if ss_tot > 0 else 1.0
        print(f"  {name:<36}: N->inf = {intercept:.4f} (slope b={slope:+.4f}, R^2={r2_fit:.4f}) | vals={[round(float(y), 4) for y in ys]}")

    ths = np.array([x["th_pi"] for x in theta_scan], dtype=float)
    dn1 = np.array([x["dNp1"] for x in theta_scan], dtype=float)
    dn5 = np.array([x["dNp5"] for x in theta_scan], dtype=float)
    for tag, arr in [("dNp(M=1) vs theta_max", dn1), ("dNp(M=5) vs theta_max", dn5)]:
        s, b = np.polyfit(ths, arr, 1)
        yp = s * ths + b
        r2_th = 1.0 - float(np.sum((arr - yp) ** 2)) / float(np.sum((arr - np.mean(arr)) ** 2))
        print(f"  N=16 {tag:<26}: slope={s:.4f}/pi, intercept={b:+.4f}, R^2={r2_th:.4f}")

    return {
        "iv_moderate": iv_moderate,
        "iv_strong125": iv_strong125,
        "iv_strong150": iv_strong150,
        "iv_global": iv_global,
        "is_rows": is_rows,
        "nf1_rows": nf1_rows,
        "theta_scan": theta_scan,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="P2-2B Large-N MPS/2TDVP Nf=2 Schwinger Scaling")
    parser.add_argument("--stage", choices=["c0", "chi", "scale", "all"], default="all")
    parser.add_argument("--chi-n20", type=int, default=128)
    parser.add_argument("--workers", type=int, default=8)
    parser.add_argument("--json-out", type=str, default="")
    args = parser.parse_args()

    t_start = time.time()
    report = {}
    if args.stage in ("c0", "all"):
        report["c0"] = run_stage_c0(workers=args.workers)
    if args.stage in ("chi", "all"):
        report["chi"] = run_stage_chi(workers=args.workers)
    if args.stage in ("scale", "all"):
        report["scale"] = run_stage_scale(chi_n20=args.chi_n20, workers=args.workers)

    report["elapsed_s"] = round(time.time() - t_start, 2)
    print(f"\nTotal runtime: {report['elapsed_s']:.2f}s")
    if args.json_out:
        with open(args.json_out, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)


if __name__ == "__main__":
    main()
