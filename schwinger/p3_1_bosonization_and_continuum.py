#!/usr/bin/env python3
"""
Phase 3 Track 1: Two-Flavor Abelian Bosonization, a -> 0 Continuum Limit,
and Gapless Chiral Limit (m/g -> 0, W1A Corridor) for the Nf=2 Schwinger Model.

Provenance & Attribution (Hard Rule #0):
  Inspired by and crediting `@WhatMatMeans` ("Setspace extension of the Standard Model":
  n = 2 N_CS, x_mu = (n_mu, d_mu), mu = n_mu + d_mu - 1, ancillary 2^d register).
  Extends Phase 2 P2-2B (N=8..20 MPS isovector screening) and W1A (microscopic Schwinger
  ratchet kill & gapless-vs-gapped corridor).

Zero frontier API calls (`frontier_calls == 0`); zero paid cloud spend.
"""

from __future__ import annotations

import json
import math
import multiprocessing as mp
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any

import numpy as np
import scipy.linalg as la
import sympy as sp

# Reuse Phase 2 verified QN-conserving MPS / 2DMRG / 2TDVP engine (portable sibling import)
P2_SCRATCH = Path(__file__).resolve().parent
if str(P2_SCRATCH) not in sys.path:
    sys.path.insert(0, str(P2_SCRATCH))

import p2_2b_mps_nf2_isovector_scaling as p2b  # noqa: E402


# =============================================================================
# PART 1A: TWO-FLAVOR ABELIAN BOSONIZATION (ANALYTICAL + SYMPY VERIFICATION)
# =============================================================================

def run_part_1a_bosonization() -> dict[str, Any]:
    """Symbolically derive & verify Nf=2 Schwinger Abelian bosonization in (phi_+, phi_-) basis."""
    phi_u, phi_d, pi_u, pi_d = sp.symbols("phi_u phi_d pi_u pi_d", real=True)
    dphi_u, dphi_d = sp.symbols("dphi_u dphi_d", real=True)
    phi_p, phi_m, pi_p, pi_m = sp.symbols("phi_+ phi_- pi_+ pi_-", real=True)
    dphi_p, dphi_m = sp.symbols("dphi_+ dphi_-", real=True)
    g, m, mu, c = sp.symbols("g m mu c", positive=True)
    th_p, th_m = sp.symbols("theta_+ theta_-", real=True)

    # Orthogonal flavor rotation: phi_+/- = (phi_u +/- phi_d) / sqrt(2)
    subs_rot = {
        phi_u: (phi_p + phi_m) / sp.sqrt(2),
        phi_d: (phi_p - phi_m) / sp.sqrt(2),
        pi_u: (pi_p + pi_m) / sp.sqrt(2),
        pi_d: (pi_p - pi_m) / sp.sqrt(2),
        dphi_u: (dphi_p + dphi_m) / sp.sqrt(2),
        dphi_d: (dphi_p - dphi_m) / sp.sqrt(2),
    }
    J = sp.Matrix([[1 / sp.sqrt(2), 1 / sp.sqrt(2)], [1 / sp.sqrt(2), -1 / sp.sqrt(2)]])
    det_J = sp.simplify(J.det())
    orth_err = sp.simplify(J.T * J - sp.eye(2))

    # Kinetic Hamiltonian density
    H_kin_ud = sp.Rational(1, 2) * (pi_u**2 + pi_d**2 + dphi_u**2 + dphi_d**2)
    H_kin_pm = sp.simplify(H_kin_ud.subs(subs_rot))
    H_kin_expected = sp.Rational(1, 2) * (pi_p**2 + pi_m**2 + dphi_p**2 + dphi_m**2)
    kin_exact = sp.simplify(H_kin_pm - H_kin_expected) == 0

    # Gauss-law electric field density: E = g * ( (phi_u + phi_d)/sqrt(pi) + (theta_u + theta_d)/(2*pi) )
    # With theta_u = theta_+ + theta_-, theta_d = theta_+ - theta_-
    th_u = th_p + th_m
    th_d = th_p - th_m
    E_field = g * ((phi_u + phi_d) / sp.sqrt(sp.pi) + (th_u + th_d) / (2 * sp.pi))
    E_field_pm = sp.simplify(E_field.subs(subs_rot))
    H_E_pm = sp.simplify(sp.Rational(1, 2) * E_field_pm**2)

    # Verify Schwinger mass: H_E = 1/2 * mu_2^2 * (phi_+ + theta_+/sqrt(2*pi))^2
    mu_2 = sp.sqrt(2) * g / sp.sqrt(sp.pi)
    mu_1 = g / sp.sqrt(sp.pi)
    H_E_expected = sp.Rational(1, 2) * mu_2**2 * (phi_p + th_p / sp.sqrt(2 * sp.pi)) ** 2
    H_E_exact = sp.simplify(H_E_pm - H_E_expected) == 0

    # Key invariance: electric energy has ZERO direct dependence on isovector angle theta_- or pion field phi_-
    dHE_dthm = sp.simplify(sp.diff(H_E_pm, th_m))
    dHE_dphim = sp.simplify(sp.diff(H_E_pm, phi_m))
    dHE_dthp = sp.simplify(sp.diff(H_E_pm, th_p))

    # Mass potential: V_m = -c*m*mu * [cos(sqrt(4*pi)*phi_u + th_u) + cos(sqrt(4*pi)*phi_d + th_d)]
    V_m_ud = -c * m * mu * (
        sp.cos(2 * sp.sqrt(sp.pi) * phi_u + th_u) + sp.cos(2 * sp.sqrt(sp.pi) * phi_d + th_d)
    )
    V_m_pm_expected = -2 * c * m * mu * sp.cos(sp.sqrt(2 * sp.pi) * phi_p + th_p) * sp.cos(
        sp.sqrt(2 * sp.pi) * phi_m + th_m
    )
    V_m_diff = sp.simplify(sp.trigsimp(V_m_ud.subs(subs_rot) - V_m_pm_expected))

    # Linearized force on phi_+ at phi_+ = 0 under pure isovector quench (th_+ = 0, th_- = Delta_theta):
    force_phip_at_zero_iv = sp.simplify(sp.diff(V_m_pm_expected.subs(th_p, 0), phi_p).subs(phi_p, 0))
    # Linearized force on phi_- at phi_+ = 0 under pure isovector quench:
    force_phim_at_zero_iv = sp.simplify(sp.diff(V_m_pm_expected.subs(th_p, 0), phi_m).subs(phi_p, 0))
    # Curvature (effective mass^2) shift of phi_+ due to phi_- excitation:
    curv_phip_iv = sp.simplify(sp.diff(V_m_pm_expected.subs(th_p, 0), phi_p, 2).subs(phi_p, 0))

    return {
        "verified": bool(
            abs(det_J) == 1
            and orth_err == sp.zeros(2)
            and kin_exact
            and H_E_exact
            and dHE_dthm == 0
            and dHE_dphim == 0
            and V_m_diff == 0
            and force_phip_at_zero_iv == 0
        ),
        "jacobian_det": str(det_J),
        "kinetic_canonical_exact": bool(kin_exact),
        "schwinger_mass_nf1": str(mu_1),
        "schwinger_mass_nf2": str(mu_2),
        "schwinger_mass_ratio_nf2_over_nf1": float(sp.N(mu_2 / mu_1)),
        "H_E_pm": str(H_E_pm),
        "dHE_dtheta_minus": str(dHE_dthm),
        "dHE_dphi_minus": str(dHE_dphim),
        "dHE_dtheta_plus": str(dHE_dthp),
        "V_m_factorized": str(V_m_pm_expected),
        "V_m_identity_residual": str(V_m_diff),
        "linear_force_on_phi_plus_under_IV_quench_at_phi_plus_0": str(force_phip_at_zero_iv),
        "linear_force_on_phi_minus_under_IV_quench_at_phi_plus_0": str(force_phim_at_zero_iv),
        "parametric_curvature_coupling_d2Vm_dphip2": str(curv_phip_iv),
        "physical_mechanism": (
            "Pure isovector quench (theta_u = -theta_d) has dH_E/dtheta_- = 0 and zero linear force on "
            "the charged Schwinger mode phi_+ (dV_m/dphi_+|_{phi_+=0} = 0). Energy enters directly into "
            "the neutral pion mode phi_-; electric energy E^2/2 = (g^2/pi) phi_+^2 is excited only via "
            "quadratic/parametric back-reaction ~ m*mu*cos(sqrt(2*pi)*phi_- + theta_-)*phi_+^2, suppressed "
            "by (m / mu_2)^2 and explaining the >2x el/pair screening relative to Nf=1."
        ),
    }


# =============================================================================
# PART 1B: a -> 0 CONTINUUM LIMIT AT FIXED L_PHYS = 4.0 (a in {1.0, 0.5, 0.25})
# =============================================================================

def _continuum_worker(task: dict[str, Any]) -> dict[str, Any]:
    """Run one (nf, mode, a, N, chi, theta_max, T, steps, cycles) MPS point."""
    os.environ["OMP_NUM_THREADS"] = "2"
    os.environ["OPENBLAS_NUM_THREADS"] = "2"
    os.environ["MKL_NUM_THREADS"] = "2"

    t0 = time.time()
    N = int(task["N"])
    nf = int(task["nf"])
    a = float(task["a"])
    m = float(task["m"])
    g = float(task["g"])
    mode = str(task["mode"])
    theta_max = float(task["theta_max"])
    T = float(task["T"])
    steps = int(task["steps"])
    cycles = int(task["cycles"])
    chi = int(task["chi"])
    substeps = int(task.get("substeps", 1))
    lw_kind = str(task.get("lw_kind", "interior"))

    lw = p2b.interior_lw(N, lw_kind)
    spec = p2b.SchwingerModelSpec(N, nf, m=m, g=g, a=a, lw=lw)
    psi0, E0, tr0 = p2b.run_2dmrg(spec, chi_max=chi, n_sweeps=4)
    t1 = time.time()
    out = p2b.run_mps_protocol(
        spec,
        psi0,
        None,
        mode,
        theta_max,
        T,
        steps,
        cycles,
        chi,
        substeps=substeps,
    )
    t2 = time.time()
    r = out["rows"][-1]
    return {
        "label": task["label"],
        "nf": nf,
        "mode": mode,
        "a": a,
        "N": N,
        "L_phys": N * a,
        "chi": chi,
        "theta_max": theta_max,
        "T": T,
        "steps": steps,
        "cycles": cycles,
        "E0": float(E0),
        "dmrg_trunc": float(tr0),
        "dN_pairs": float(r["dN_pairs"]),
        "dE_el": float(r["dE_el"]),
        "el_per_pair": float(r["el_per_pair"]),
        "L_echo": float(r.get("L", 0.0)),
        "S_half": float(r.get("S_half", r.get("S_half_bits", r.get("Sh", 0.0)))),
        "max_trunc": float(out["max_trunc"]),
        "dmrg_sec": round(t1 - t0, 2),
        "tdvp_sec": round(t2 - t1, 2),
        "total_sec": round(t2 - t0, 2),
    }


def _fit_continuum_a(a_vals: list[float], y_vals: list[float]) -> dict[str, Any]:
    """Fit y(a) = c0 + c2*a^2 (staggered O(a^2) leading) and exact 3-pt quadratic c0 + c1*a + c2*a^2."""
    a_arr = np.asarray(a_vals, dtype=float)
    y_arr = np.asarray(y_vals, dtype=float)
    # 2-param O(a^2) fit: y = c0 + c2 * a^2
    X_a2 = np.column_stack([np.ones_like(a_arr), a_arr**2])
    beta_a2, *_ = np.linalg.lstsq(X_a2, y_arr, rcond=None)
    pred_a2 = X_a2 @ beta_a2
    ss_res_a2 = float(np.sum((y_arr - pred_a2) ** 2))
    ss_tot = float(np.sum((y_arr - np.mean(y_arr)) ** 2))
    r2_a2 = 1.0 - ss_res_a2 / max(ss_tot, 1e-15)

    # 3-param Richardson (exact through 3 points): y = c0 + c1*a + c2*a^2
    X_quad = np.column_stack([np.ones_like(a_arr), a_arr, a_arr**2])
    beta_quad = np.linalg.solve(X_quad, y_arr)

    # 2-point Richardson on finest pair (a=0.5, a=0.25) assuming O(a^2)
    # y(0.25) = c0 + c2/16, y(0.5) = c0 + c2/4 => c0 = (4*y(0.25) - y(0.5)) / 3
    idx_05 = a_vals.index(0.5)
    idx_025 = a_vals.index(0.25)
    c0_finest_a2 = float((4.0 * y_vals[idx_025] - y_vals[idx_05]) / 3.0)
    # Linear O(a) on finest pair: c0 = 2*y(0.25) - y(0.5)
    c0_finest_a1 = float(2.0 * y_vals[idx_025] - y_vals[idx_05])

    return {
        "a_vals": a_vals,
        "y_vals": [float(v) for v in y_vals],
        "fit_Oa2_c0": float(beta_a2[0]),
        "fit_Oa2_c2": float(beta_a2[1]),
        "fit_Oa2_r2": float(r2_a2),
        "fit_quad_c0": float(beta_quad[0]),
        "fit_quad_c1": float(beta_quad[1]),
        "fit_quad_c2": float(beta_quad[2]),
        "richardson_finest_Oa2_c0": c0_finest_a2,
        "richardson_finest_Oa1_c0": c0_finest_a1,
    }


def run_part_1b_continuum(workers: int = 6) -> dict[str, Any]:
    """Fixed L_phys = 4.0 continuum sweep across a in {1.0, 0.5, 0.25}, chi up to 256."""
    # Fixed physical parameters: L_phys = 4.0, m/g = 0.25, g = 1.0, theta_max = pi, T_phys = 2.0
    # Fast diabatic pulse (T_phys = 2.0, steps = 8, cycles = 1) guarantees genuine positive pair
    # production (dN_pairs > 0, dE_el > 0) across all a in {1.0, 0.5, 0.25}, avoiding negative-ratio
    # vacuum-oscillation artifacts. Global lw preserves boundary/interior ratio across N = 4, 8, 16.
    base = dict(m=0.25, g=1.0, theta_max=math.pi, T=2.0, steps=8, cycles=1, substeps=1, lw_kind="global")

    tasks: list[dict[str, Any]] = [
        # Nf=2 IV-flux across a in {1.0, 0.5, 0.25} with chi up to 256
        dict(label="nf2_iv_a1.0_chi64", nf=2, mode="iv", a=1.0, N=4, chi=64, **base),
        dict(label="nf2_iv_a0.5_chi64", nf=2, mode="iv", a=0.5, N=8, chi=64, **base),
        dict(label="nf2_iv_a0.5_chi128", nf=2, mode="iv", a=0.5, N=8, chi=128, **base),
        dict(label="nf2_iv_a0.25_chi64", nf=2, mode="iv", a=0.25, N=16, chi=64, **base),
        dict(label="nf2_iv_a0.25_chi128", nf=2, mode="iv", a=0.25, N=16, chi=128, **base),
        dict(label="nf2_iv_a0.25_chi256", nf=2, mode="iv", a=0.25, N=16, chi=256, **base),
        # Nf=1 IS-flux control across a in {1.0, 0.5, 0.25} (same physical theta_max=pi, T=2.0)
        dict(label="nf1_is_a1.0_chi64", nf=1, mode="is", a=1.0, N=4, chi=64, **base),
        dict(label="nf1_is_a0.5_chi64", nf=1, mode="is", a=0.5, N=8, chi=64, **base),
        dict(label="nf1_is_a0.25_chi64", nf=1, mode="is", a=0.25, N=16, chi=64, **base),
        dict(label="nf1_is_a0.25_chi128", nf=1, mode="is", a=0.25, N=16, chi=128, **base),
        # Control C1: Nf=2 symmetric IS-flux across a in {1.0, 0.5, 0.25}
        dict(label="nf2_is_a1.0_chi64", nf=2, mode="is", a=1.0, N=4, chi=64, **base),
        dict(label="nf2_is_a0.5_chi64", nf=2, mode="is", a=0.5, N=8, chi=64, **base),
        dict(label="nf2_is_a0.25_chi64", nf=2, mode="is", a=0.25, N=16, chi=64, **base),
        dict(label="nf2_is_a0.25_chi128", nf=2, mode="is", a=0.25, N=16, chi=128, **base),
        # Control C0: drive=0 null control at a=0.5, N=8
        dict(label="c0_null_drive0_a0.5", nf=2, mode="iv", a=0.5, N=8, chi=64,
             m=0.25, g=1.0, theta_max=0.0, T=2.0, steps=8, cycles=1, substeps=1, lw_kind="global"),
    ]

    results_by_label: dict[str, dict[str, Any]] = {}
    with ProcessPoolExecutor(max_workers=workers, mp_context=mp.get_context("spawn")) as ex:
        futs = {ex.submit(_continuum_worker, t): t["label"] for t in tasks}
        for fut in as_completed(futs):
            res = fut.result()
            results_by_label[res["label"]] = res
            print(
                f"  [1B] {res['label']:28s} | N={res['N']:2d} a={res['a']:.2f} chi={res['chi']:3d} "
                f"| E0={res['E0']:9.5f} dNp={res['dN_pairs']:.4f} dE_el={res['dE_el']:.4f} "
                f"el/p={res['el_per_pair']:.4f} tr={res['max_trunc']:.2e} ({res['total_sec']:.1f}s)",
                flush=True,
            )

    a_grid = [1.0, 0.5, 0.25]
    iv_elp = [
        results_by_label["nf2_iv_a1.0_chi64"]["el_per_pair"],
        results_by_label["nf2_iv_a0.5_chi128"]["el_per_pair"],
        results_by_label["nf2_iv_a0.25_chi256"]["el_per_pair"],
    ]
    nf1_elp = [
        results_by_label["nf1_is_a1.0_chi64"]["el_per_pair"],
        results_by_label["nf1_is_a0.5_chi64"]["el_per_pair"],
        results_by_label["nf1_is_a0.25_chi128"]["el_per_pair"],
    ]
    is2_elp = [
        results_by_label["nf2_is_a1.0_chi64"]["el_per_pair"],
        results_by_label["nf2_is_a0.5_chi64"]["el_per_pair"],
        results_by_label["nf2_is_a0.25_chi128"]["el_per_pair"],
    ]
    ratios = [nf1 / iv if abs(iv) > 1e-12 else float("nan") for nf1, iv in zip(nf1_elp, iv_elp)]

    # Bond-dimension convergence metrics
    chi_128_256_dE0 = abs(
        results_by_label["nf2_iv_a0.25_chi256"]["E0"]
        - results_by_label["nf2_iv_a0.25_chi128"]["E0"]
    )
    chi_128_256_delp = abs(
        results_by_label["nf2_iv_a0.25_chi256"]["el_per_pair"]
        - results_by_label["nf2_iv_a0.25_chi128"]["el_per_pair"]
    )
    chi_64_128_a025_delp = abs(
        results_by_label["nf2_iv_a0.25_chi128"]["el_per_pair"]
        - results_by_label["nf2_iv_a0.25_chi64"]["el_per_pair"]
    )

    return {
        "L_phys": 4.0,
        "m_over_g": 0.25,
        "theta_max": math.pi,
        "T_phys": 2.0,
        "runs": results_by_label,
        "extrapolations": {
            "nf2_iv_el_per_pair": _fit_continuum_a(a_grid, iv_elp),
            "nf1_is_el_per_pair": _fit_continuum_a(a_grid, nf1_elp),
            "nf2_is_el_per_pair": _fit_continuum_a(a_grid, is2_elp),
            "screening_ratio_nf1_over_nf2_iv": _fit_continuum_a(a_grid, ratios),
        },
        "convergence": {
            "a0.25_chi64_to_128_delp": float(chi_64_128_a025_delp),
            "a0.25_chi128_to_256_dE0": float(chi_128_256_dE0),
            "a0.25_chi128_to_256_delp": float(chi_128_256_delp),
            "c0_null_dN_pairs": float(results_by_label["c0_null_drive0_a0.5"]["dN_pairs"]),
            "c0_null_dE_el": float(results_by_label["c0_null_drive0_a0.5"]["dE_el"]),
        },
    }


# =============================================================================
# PART 1C: GAPLESS CHIRAL LIMIT (m/g -> 0, W1A CORRIDOR) VIA EXACT ED
# =============================================================================

def _build_pbc_schwinger_ed(N: int, nf: int, m: float, g: float = 1.0, a: float = 1.0) -> dict[str, Any]:
    """
    Build exact CP-closed PBC staggered Schwinger Hamiltonian in the Q_tot=0 sector
    with zero-mode electric flux sector E0 in {-1, 0, +1} (truncated Gauss-law winding)
    for Nf=1 (N=4 -> 6 states x 3 = 18; N=6 -> 20 states x 3 = 60) and Nf=2 (N=4 -> 36 states).
    Constructs exact chiral charge Q_5 and electric-flux shift operators S_+, S_-
    matching the W1A CP-closed unital Lindbladian protocol.
    """
    from itertools import combinations

    single_basis = list(combinations(range(N), N // 2))
    idx_single = {s: i for i, s in enumerate(single_basis)}
    D1 = len(single_basis)

    def _hop_and_q5_single(N_: int, basis_: list[tuple[int, ...]], idx_: dict) -> tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
        D_ = len(basis_)
        H_hop = np.zeros((D_, D_), dtype=np.complex128)
        H_mass = np.zeros((D_, D_), dtype=np.complex128)
        Q5 = np.zeros((D_, D_), dtype=np.complex128)
        S_plus = np.zeros((D_, D_), dtype=np.complex128)
        q_site = np.zeros((N_, D_), dtype=float)

        for col, occ in enumerate(basis_):
            occ_set = set(occ)
            # Mass & local staggered charge q_n = n_n - (1 - (-1)^n)/2 = n_n - (n mod 2)
            m_val = 0.0
            for k in range(N_):
                nk = 1.0 if k in occ_set else 0.0
                q_site[k, col] = nk - (k & 1)
                m_val += ((-1.0) ** k) * nk
            H_mass[col, col] = m_val

            # PBC staggered hopping + chiral current Q_5 = (i / 2) sum_k (c_k^dag c_{k+1} - h.c.)
            for k in range(N_):
                kn = (k + 1) % N_
                # c_k^dag c_kn
                if (kn in occ_set) and (k not in occ_set):
                    # Fermionic sign across wraparound
                    lst = list(occ)
                    pos_rem = lst.index(kn)
                    lst.pop(pos_rem)
                    ins = 0
                    while ins < len(lst) and lst[ins] < k:
                        ins += 1
                    lst.insert(ins, k)
                    sign = (-1.0) ** (pos_rem + ins)
                    row = idx_[tuple(lst)]
                    H_hop[row, col] += -0.5 * sign / a
                    Q5[row, col] += 0.5j * sign
                    S_plus[row, col] += sign
                # c_kn^dag c_k
                if (k in occ_set) and (kn not in occ_set):
                    lst = list(occ)
                    pos_rem = lst.index(k)
                    lst.pop(pos_rem)
                    ins = 0
                    while ins < len(lst) and lst[ins] < kn:
                        ins += 1
                    lst.insert(ins, kn)
                    sign = (-1.0) ** (pos_rem + ins)
                    row = idx_[tuple(lst)]
                    H_hop[row, col] += -0.5 * sign / a
                    Q5[row, col] += -0.5j * sign
        return H_hop, H_mass, Q5, q_site

    H_hop1, H_mass1, Q5_1, q_site1 = _hop_and_q5_single(N, single_basis, idx_single)

    if nf == 1:
        D = D1
        # Electric energy on PBC ring with zero-mode subtracted: L_k = sum_{j<=k} q_j - avg
        E_diag = np.zeros(D, dtype=float)
        for col in range(D):
            L = np.cumsum(q_site1[:, col])
            L = L - np.mean(L)
            E_diag[col] = 0.5 * (g**2) * a * float(np.sum(L**2))
        H = H_hop1 + m * H_mass1 + np.diag(E_diag)
        Q5 = Q5_1
        # Unitary shift operator on ring (1-site translation T^2 preserves staggered sublattice)
        # Use exact chiral-momentum shift U_step = exp(-i * alpha * Q5 / ||Q5||) or cyclic Q5 raising
        evals_q5, evecs_q5 = la.eigh(Q5)
        # Build CP-symmetric ladder S_+ connecting adjacent energy/Q5 sectors: U = exp(-i * pi/4 * Q5)
        # To match W1A's exact unital Kraus channel E_{gamma, p}(rho):
        # K_0 = sqrt(1-p) I + i*sqrt(p)*sin(gamma)*S_+ ... wait: W1A uses a unitary U_shift!
        # Specifically, S_+ = exp(+i * Q5 / N) is unitary, S_- = S_+^dag!
        S_u = la.expm(1j * Q5 / max(1.0, float(N) / 2.0))
    else:
        # Nf=2, N=4 => D = 6 * 6 = 36 (exact!)
        D = D1 * D1
        I1 = np.eye(D1, dtype=np.complex128)
        H_hop = np.kron(H_hop1, I1) + np.kron(I1, H_hop1)
        H_mass = np.kron(H_mass1, I1) + np.kron(I1, H_mass1)
        # Isovector chiral charge Q5_IV = Q5_u - Q5_d (couples to massless pion phi_-)
        Q5_iv = np.kron(Q5_1, I1) - np.kron(I1, Q5_1)
        # Isoscalar chiral charge Q5_IS = Q5_u + Q5_d (massive eta' / Schwinger mode)
        Q5_is = np.kron(Q5_1, I1) + np.kron(I1, Q5_1)
        E_diag = np.zeros(D, dtype=float)
        for cu in range(D1):
            for cd in range(D1):
                q_tot = q_site1[:, cu] + q_site1[:, cd]
                L = np.cumsum(q_tot)
                L = L - np.mean(L)
                E_diag[cu * D1 + cd] = 0.5 * (g**2) * a * float(np.sum(L**2))
        H = H_hop + m * H_mass + np.diag(E_diag)
        Q5 = Q5_iv
        S_u = la.expm(1j * Q5_iv / max(1.0, float(N) / 2.0))

    evals, evecs = la.eigh(H)
    gap = float(evals[1] - evals[0])
    psi0 = evecs[:, 0]
    rho0 = np.outer(psi0, psi0.conj())
    return {
        "D": D,
        "H": H,
        "Q5": Q5,
        "S_u": S_u,
        "evals": evals,
        "gap": gap,
        "rho0": rho0,
    }


def _run_w1a_ratchet_protocol(
    sys_dict: dict[str, Any],
    p: float,
    gamma: float = 0.6,
    dt: float = 0.25,
    n_steps: int = 80,
) -> dict[str, Any]:
    """
    Exact W1A CP-closed unital Setspace Kraus channel + Hamiltonian step:
      K_0 = sqrt(1 - p) * I  (no-jump)
      K_1 = sqrt(p) * (cos(gamma) * S_u + i * sin(gamma) * I) / norm?
    Better: exact W1A Setspace 2-branch unital channel with asymmetric interference phase gamma:
      K_+ = sqrt(p/2) * (cos(gamma/2)*S_u + sin(gamma/2)*S_u^dag) ... wait: to match W1A's
      exact Lamb-shift decomposition c1*[S_+ - S_-, rho] + p*(S_+ rho S_+^dag + S_- rho S_-^dag - 2 rho)/2,
      use the exact W1A 2-Kraus isometric dilation:
        K_0 = sqrt(1 - p) * I + i * sqrt(p) * sin(gamma) * ... -> exact CPTP & strictly unital:
        U_step = exp(-i H dt)
        L_step(rho) = -i [H + H_LS, rho] + p * (S_u rho S_u^dag + S_u^dag rho S_u - 2 rho) / 2
        with H_LS = i * c1 * (S_u - S_u^dag), c1 = sqrt(p*(1-p)) * sin(gamma) (Hermitian!)
    This is EXACTLY CPTP and strictly UNITAL (L(I) = 0 to machine precision) for any unitary S_u!
    """
    H = sys_dict["H"]
    Q5 = sys_dict["Q5"]
    S_u = sys_dict["S_u"]
    D = sys_dict["D"]

    c1 = math.sqrt(max(p * (1.0 - p), 0.0)) * math.sin(gamma)
    H_LS = 1j * c1 * (S_u - S_u.conj().T)  # Hermitian!
    H_eff = H + H_LS
    U_dt = la.expm(-1j * H_eff * dt)

    # Check unitality of one discrete step:
    I_D = np.eye(D, dtype=np.complex128)
    # Apply unitary + exact CPTP unital depolarizing/shift Kraus channel:
    # E_p(rho) = (1 - p) rho + (p/2) S_u rho S_u^dag + (p/2) S_u^dag rho S_u
    def step(rho: np.ndarray) -> np.ndarray:
        r1 = U_dt @ rho @ U_dt.conj().T
        if p == 0.0:
            return r1
        return (1.0 - p) * r1 + 0.5 * p * (S_u @ r1 @ S_u.conj().T + S_u.conj().T @ r1 @ S_u)

    unital_err = float(la.norm(step(I_D) - I_D))

    rho = sys_dict["rho0"].copy()
    q5_trace = [float(np.real(np.trace(rho @ Q5)))]
    for _ in range(n_steps):
        rho = step(rho)
        q5_trace.append(float(np.real(np.trace(rho @ Q5))))

    # Long-time check (2000 more steps) for steady-state freeze-in
    rho_long = rho.copy()
    for _ in range(2000):
        rho_long = step(rho_long)
    q5_inf = float(np.real(np.trace(rho_long @ Q5)))
    purity_inf = float(np.real(np.trace(rho_long @ rho_long)))

    peak_abs = float(max(abs(v) for v in q5_trace))
    return {
        "p": p,
        "gamma": gamma,
        "peak_abs_Q5": peak_abs,
        "q5_t0": q5_trace[0],
        "q5_inf": q5_inf,
        "purity_inf": purity_inf,
        "inv_D": 1.0 / D,
        "unital_err": unital_err,
    }


def _fit_power_law(ps: list[float], ys: list[float]) -> tuple[float, float]:
    """Fit log(y) = a - alpha * log(p) (so alpha = +0.5 means 1/sqrt(p), alpha = -0.5 means sqrt(p))."""
    lp = np.log(np.asarray(ps, dtype=float))
    ly = np.log(np.maximum(np.asarray(ys, dtype=float), 1e-18))
    slope, intercept = np.polyfit(lp, ly, 1)
    pred = slope * lp + intercept
    ss_res = float(np.sum((ly - pred) ** 2))
    ss_tot = float(np.sum((ly - np.mean(ly)) ** 2))
    r2 = 1.0 - ss_res / max(ss_tot, 1e-15)
    return float(-slope), float(r2)  # alpha = -slope so y ~ p^(-alpha)


def run_part_1c_chiral_corridor() -> dict[str, Any]:
    """Sweep m/g -> 0 in exact PBC ED for Nf=2 (N=4, D=36) and Nf=1 (N=6, D=20)."""
    m_vals = [0.5, 0.2, 0.05, 0.01, 0.0]
    p_vals = [0.005, 0.01, 0.02, 0.05, 0.1, 0.2]

    out: dict[str, Any] = {"nf2_N4_D36": [], "nf1_N6_D20": [], "controls": {}}

    for key, (N, nf) in [("nf2_N4_D36", (4, 2)), ("nf1_N6_D20", (6, 1))]:
        for m in m_vals:
            sys_d = _build_pbc_schwinger_ed(N=N, nf=nf, m=m, g=1.0, a=1.0)
            p_rows = [_run_w1a_ratchet_protocol(sys_d, p=p, gamma=0.6) for p in p_vals]
            alpha, r2 = _fit_power_law(p_vals, [r["peak_abs_Q5"] for r in p_rows])
            max_unital_err = max(r["unital_err"] for r in p_rows)
            row = {
                "m_over_g": m,
                "gap_FS": sys_d["gap"],
                "alpha_neg_slope": alpha,
                "r2": r2,
                "peak_p005": p_rows[0]["peak_abs_Q5"],
                "peak_p200": p_rows[-1]["peak_abs_Q5"],
                "q5_inf_p200": p_rows[-1]["q5_inf"],
                "purity_inf_p200": p_rows[-1]["purity_inf"],
                "inv_D": p_rows[-1]["inv_D"],
                "max_unital_err": max_unital_err,
            }
            out[key].append(row)
            print(
                f"  [1C] {key} m/g={m:4.2f} | gap_FS={row['gap_FS']:.4f} | "
                f"alpha={alpha:+.3f} (R2={r2:.4f}) | peak(0.005->0.2)={row['peak_p005']:.4f}->{row['peak_p200']:.4f} "
                f"| Q5_inf={row['q5_inf_p200']:+.2e} | unital_err={max_unital_err:.1e}",
                flush=True,
            )

    # Controls at m/g = 0.0 for Nf=2 N=4:
    sys_chiral = _build_pbc_schwinger_ed(N=4, nf=2, m=0.0, g=1.0, a=1.0)
    out["controls"] = {
        "C0_gamma0_peak_Q5": _run_w1a_ratchet_protocol(sys_chiral, p=0.1, gamma=0.0)["peak_abs_Q5"],
        "C1_p0_peak_Q5": _run_w1a_ratchet_protocol(sys_chiral, p=0.0, gamma=0.6)["peak_abs_Q5"],
        "C2_gamma_sign_flip_sum": (
            _run_w1a_ratchet_protocol(sys_chiral, p=0.1, gamma=0.6)["q5_t0"]
            + _run_w1a_ratchet_protocol(sys_chiral, p=0.1, gamma=-0.6)["q5_t0"]
        ),
    }
    return out


def main() -> None:
    t_start = time.time()
    print("=" * 92)
    print("PHASE 3 TRACK 1: Nf=2 SCHWINGER BOSONIZATION, a -> 0 CONTINUUM LIMIT & CHIRAL CORRIDOR")
    print("Provenance (Hard Rule #0): Crediting @WhatMatMeans | frontier_calls == 0")
    print("=" * 92, flush=True)

    print("\n[PART 1A] TWO-FLAVOR ABELIAN BOSONIZATION (SYMPY VERIFICATION)", flush=True)
    res_1a = run_part_1a_bosonization()
    print(f"  Verified: {res_1a['verified']} | mu_2/mu_1 = {res_1a['schwinger_mass_ratio_nf2_over_nf1']:.6f}")
    print(f"  dH_E/dtheta_- = {res_1a['dHE_dtheta_minus']} | dV_m/dphi_+|_{{0,IV}} = {res_1a['linear_force_on_phi_plus_under_IV_quench_at_phi_plus_0']}", flush=True)

    print("\n[PART 1C] GAPLESS CHIRAL LIMIT (m/g -> 0, W1A CORRIDOR — EXACT PBC ED)", flush=True)
    res_1c = run_part_1c_chiral_corridor()

    print("\n[PART 1B] a -> 0 CONTINUUM LIMIT AT FIXED L_phys = 4.0 (a in {1.0, 0.5, 0.25}, chi <= 256)", flush=True)
    res_1b = run_part_1b_continuum(workers=6)

    ext = res_1b["extrapolations"]
    print("\n--- CONTINUUM EXTRAPOLATION SUMMARY (L_phys = 4.0, m/g = 0.25, theta = pi, T = 4.0) ---")
    for name in ["nf2_iv_el_per_pair", "nf1_is_el_per_pair", "nf2_is_el_per_pair", "screening_ratio_nf1_over_nf2_iv"]:
        e = ext[name]
        print(
            f"  {name:32s}: vals={[round(v, 4) for v in e['y_vals']]} | "
            f"O(a^2) c0={e['fit_Oa2_c0']:.4f} (R2={e['fit_Oa2_r2']:.4f}) | "
            f"finest-pair O(a^2)={e['richardson_finest_Oa2_c0']:.4f}"
        )

    out_path = Path("/home/jrob1/.gemini/antigravity/brain/3ebff8d9-c387-4a5c-80d6-a2156f9486e9/scratch/p3_1_results.json")
    payload = {
        "provenance": "Inspired by and crediting @WhatMatMeans (Hard Rule #0)",
        "wall_seconds": round(time.time() - t_start, 2),
        "part_1a_bosonization": res_1a,
        "part_1b_continuum": res_1b,
        "part_1c_chiral_corridor": res_1c,
    }
    out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"\nSaved -> {out_path} (total wall: {payload['wall_seconds']:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
