#!/usr/bin/env python3
"""
Phase 4 Track 4.2: Nf=2 Schwinger Multi-Cycle Adiabatic Continuum Sweep
(L_phys in {4.0, 6.0}, a in {1.0, 0.5, 0.25}, T_cycle = 8.0, M = 1..2)
and 1/L Finite-Volume Chiral Gap Scaling (m/g = 0, N in {4, 6, 8}).

Provenance & Attribution (Hard Rule #0):
  Inspired by and crediting `@WhatMatMeans` ("Setspace extension of the Standard Model":
  n = 2 N_CS, x_mu = (n_mu, d_mu), mu = n_mu + d_mu - 1, ancillary 2^d register).
  Extends Phase 2 P2-2B and Phase 3 P3-1 (bosonization + diabatic a -> 0 continuum limit).

Zero frontier API calls (`frontier_calls == 0`); zero paid cloud spend.
"""

from __future__ import annotations

import itertools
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
import scipy.sparse as sp
import scipy.sparse.linalg as spla

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import p2_2b_mps_nf2_isovector_scaling as p2b  # noqa: E402
import p3_1_bosonization_and_continuum as p3_1  # noqa: E402


# =============================================================================
# PART 4.2A: MULTI-CYCLE ADIABATIC CONTINUUM SWEEP (L_phys = 4.0 & 6.0)
# =============================================================================

def _adiabatic_worker(task: dict[str, Any]) -> dict[str, Any]:
    """Run one multi-cycle adiabatic MPS trajectory (returns both M=1 and M=2 metrics)."""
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
    T_half = float(task["T_half"])
    steps = int(task["steps"])
    cycles = int(task["cycles"])
    chi = int(task["chi"])
    substeps = int(task.get("substeps", 1))
    lw_kind = str(task.get("lw_kind", "global"))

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
        T_half,
        steps,
        cycles,
        chi,
        substeps=substeps,
    )
    t2 = time.time()

    rows_out = []
    for r in out["rows"]:
        rows_out.append(
            {
                "M": int(r["M"]),
                "L_echo": float(r.get("L", 0.0)),
                "S_half": float(r.get("Sh", 0.0)),
                "dN_pairs": float(r["dN_pairs"]),
                "dE_el": float(r["dE_el"]),
                "el_per_pair": float(r["el_per_pair"]),
            }
        )

    return {
        "label": task["label"],
        "nf": nf,
        "mode": mode,
        "a": a,
        "N": N,
        "L_phys": N * a,
        "chi": chi,
        "theta_max": theta_max,
        "T_half": T_half,
        "T_cycle": 2.0 * T_half,
        "steps": steps,
        "cycles": cycles,
        "E0": float(E0),
        "dmrg_trunc": float(tr0),
        "rows": rows_out,
        "max_trunc": float(out["max_trunc"]),
        "dmrg_sec": round(t1 - t0, 2),
        "tdvp_sec": round(t2 - t1, 2),
        "total_sec": round(t2 - t0, 2),
    }


def run_part_42a_adiabatic_continuum(workers: int = 6) -> dict[str, Any]:
    """
    Multi-cycle adiabatic quench (T_half = 4.0 => T_cycle = 8.0 per full 0->pi->0 ramp,
    cycles = 2 => total duration 16.0, dt = 0.5, m/g = 0.25, g = 1.0, theta_max = pi)
    across a in {1.0, 0.5, 0.25} at both L_phys = 4.0 and L_phys = 6.0.
    """
    base = dict(m=0.25, g=1.0, theta_max=math.pi, T_half=4.0, steps=8, cycles=2, substeps=1, lw_kind="global")

    tasks: list[dict[str, Any]] = [
        # --- L_phys = 4.0 (N = 4, 8, 16) ---
        dict(label="L4_nf2_iv_a1.0_chi64", nf=2, mode="iv", a=1.0, N=4, chi=64, **base),
        dict(label="L4_nf2_iv_a0.5_chi64", nf=2, mode="iv", a=0.5, N=8, chi=64, **base),
        dict(label="L4_nf2_iv_a0.5_chi128", nf=2, mode="iv", a=0.5, N=8, chi=128, **base),
        dict(label="L4_nf2_iv_a0.25_chi64", nf=2, mode="iv", a=0.25, N=16, chi=64, **base),
        dict(label="L4_nf2_iv_a0.25_chi128", nf=2, mode="iv", a=0.25, N=16, chi=128, **base),
        dict(label="L4_nf1_is_a1.0_chi64", nf=1, mode="is", a=1.0, N=4, chi=64, **base),
        dict(label="L4_nf1_is_a0.5_chi64", nf=1, mode="is", a=0.5, N=8, chi=64, **base),
        dict(label="L4_nf1_is_a0.25_chi128", nf=1, mode="is", a=0.25, N=16, chi=128, **base),
        dict(label="L4_nf2_is_a1.0_chi64", nf=2, mode="is", a=1.0, N=4, chi=64, **base),
        dict(label="L4_nf2_is_a0.5_chi64", nf=2, mode="is", a=0.5, N=8, chi=64, **base),
        dict(label="L4_nf2_is_a0.25_chi128", nf=2, mode="is", a=0.25, N=16, chi=128, **base),
        # --- L_phys = 6.0 (N = 6, 12, 24) ---
        dict(label="L6_nf2_iv_a1.0_chi64", nf=2, mode="iv", a=1.0, N=6, chi=64, **base),
        dict(label="L6_nf2_iv_a0.5_chi64", nf=2, mode="iv", a=0.5, N=12, chi=64, **base),
        dict(label="L6_nf2_iv_a0.5_chi128", nf=2, mode="iv", a=0.5, N=12, chi=128, **base),
        dict(label="L6_nf2_iv_a0.25_chi64", nf=2, mode="iv", a=0.25, N=24, chi=64, **base),
        dict(label="L6_nf2_iv_a0.25_chi96", nf=2, mode="iv", a=0.25, N=24, chi=96, **base),
        dict(label="L6_nf1_is_a1.0_chi64", nf=1, mode="is", a=1.0, N=6, chi=64, **base),
        dict(label="L6_nf1_is_a0.5_chi64", nf=1, mode="is", a=0.5, N=12, chi=64, **base),
        dict(label="L6_nf1_is_a0.25_chi96", nf=1, mode="is", a=0.25, N=24, chi=96, **base),
        dict(label="L6_nf2_is_a1.0_chi64", nf=2, mode="is", a=1.0, N=6, chi=64, **base),
        dict(label="L6_nf2_is_a0.5_chi64", nf=2, mode="is", a=0.5, N=12, chi=64, **base),
        dict(label="L6_nf2_is_a0.25_chi96", nf=2, mode="is", a=0.25, N=24, chi=96, **base),
        # --- Null Control C0 (drive = 0 at L_phys = 6.0, a = 0.5, N = 12) ---
        dict(
            label="L6_c0_null_drive0_a0.5",
            nf=2,
            mode="iv",
            a=0.5,
            N=12,
            chi=64,
            m=0.25,
            g=1.0,
            theta_max=0.0,
            T_half=4.0,
            steps=8,
            cycles=2,
            substeps=1,
            lw_kind="global",
        ),
    ]

    # Submit heaviest tasks first so parallel workers stay load-balanced
    tasks_sorted = sorted(tasks, key=lambda t: -(t["N"] * t["nf"] * t["chi"]))

    runs: dict[str, dict[str, Any]] = {}
    with ProcessPoolExecutor(max_workers=workers, mp_context=mp.get_context("spawn")) as ex:
        futs = {ex.submit(_adiabatic_worker, t): t["label"] for t in tasks_sorted}
        for fut in as_completed(futs):
            res = fut.result()
            runs[res["label"]] = res
            r1, r2 = res["rows"][0], res["rows"][-1]
            print(
                f"  [4.2A] {res['label']:26s} | L={res['L_phys']:.1f} N={res['N']:2d} a={res['a']:.2f} chi={res['chi']:3d} "
                f"| M1 el/p={r1['el_per_pair']:.4f} (dNp={r1['dN_pairs']:.3f}) "
                f"| M2 el/p={r2['el_per_pair']:.4f} (dNp={r2['dN_pairs']:.3f}) "
                f"| tr={res['max_trunc']:.2e} ({res['total_sec']:.1f}s)",
                flush=True,
            )

    def _summarize_volume(prefix: str, chi_iv_025: str, chi_other_025: str) -> dict[str, Any]:
        a_grid = [1.0, 0.5, 0.25]
        out_v: dict[str, Any] = {}
        for m_idx, m_tag in [(0, "M1"), (1, "M2")]:
            iv_vals = [
                runs[f"{prefix}_nf2_iv_a1.0_chi64"]["rows"][m_idx]["el_per_pair"],
                runs[f"{prefix}_nf2_iv_a0.5_chi128"]["rows"][m_idx]["el_per_pair"],
                runs[f"{prefix}_nf2_iv_a0.25_{chi_iv_025}"]["rows"][m_idx]["el_per_pair"],
            ]
            nf1_vals = [
                runs[f"{prefix}_nf1_is_a1.0_chi64"]["rows"][m_idx]["el_per_pair"],
                runs[f"{prefix}_nf1_is_a0.5_chi64"]["rows"][m_idx]["el_per_pair"],
                runs[f"{prefix}_nf1_is_a0.25_{chi_other_025}"]["rows"][m_idx]["el_per_pair"],
            ]
            is2_vals = [
                runs[f"{prefix}_nf2_is_a1.0_chi64"]["rows"][m_idx]["el_per_pair"],
                runs[f"{prefix}_nf2_is_a0.5_chi64"]["rows"][m_idx]["el_per_pair"],
                runs[f"{prefix}_nf2_is_a0.25_{chi_other_025}"]["rows"][m_idx]["el_per_pair"],
            ]
            r_nf1 = [n1 / iv if abs(iv) > 1e-12 else float("nan") for n1, iv in zip(nf1_vals, iv_vals)]
            r_is2 = [i2 / iv if abs(iv) > 1e-12 else float("nan") for i2, iv in zip(is2_vals, iv_vals)]
            out_v[m_tag] = {
                "nf2_iv_el_per_pair": p3_1._fit_continuum_a(a_grid, iv_vals),
                "nf1_is_el_per_pair": p3_1._fit_continuum_a(a_grid, nf1_vals),
                "nf2_is_el_per_pair": p3_1._fit_continuum_a(a_grid, is2_vals),
                "screening_ratio_nf1_over_nf2_iv": p3_1._fit_continuum_a(a_grid, r_nf1),
                "screening_ratio_nf2_is_over_nf2_iv": p3_1._fit_continuum_a(a_grid, r_is2),
            }
        return out_v

    ext_L4 = _summarize_volume("L4", "chi128", "chi128")
    ext_L6 = _summarize_volume("L6", "chi96", "chi96")

    conv = {
        "L4_a0.25_chi64_vs_128_M1_delp": abs(
            runs["L4_nf2_iv_a0.25_chi128"]["rows"][0]["el_per_pair"]
            - runs["L4_nf2_iv_a0.25_chi64"]["rows"][0]["el_per_pair"]
        ),
        "L4_a0.25_chi64_vs_128_M2_delp": abs(
            runs["L4_nf2_iv_a0.25_chi128"]["rows"][1]["el_per_pair"]
            - runs["L4_nf2_iv_a0.25_chi64"]["rows"][1]["el_per_pair"]
        ),
        "L6_a0.25_chi64_vs_96_M1_delp": abs(
            runs["L6_nf2_iv_a0.25_chi96"]["rows"][0]["el_per_pair"]
            - runs["L6_nf2_iv_a0.25_chi64"]["rows"][0]["el_per_pair"]
        ),
        "L6_a0.25_chi64_vs_96_M2_delp": abs(
            runs["L6_nf2_iv_a0.25_chi96"]["rows"][1]["el_per_pair"]
            - runs["L6_nf2_iv_a0.25_chi64"]["rows"][1]["el_per_pair"]
        ),
        "L6_c0_null_M2_dN_pairs": runs["L6_c0_null_drive0_a0.5"]["rows"][1]["dN_pairs"],
        "L6_c0_null_M2_dE_el": runs["L6_c0_null_drive0_a0.5"]["rows"][1]["dE_el"],
    }

    return {
        "runs": runs,
        "extrapolations_L4": ext_L4,
        "extrapolations_L6": ext_L6,
        "convergence_and_controls": conv,
    }


# =============================================================================
# PART 4.2B: EXACT SPARSE 1/L FINITE-VOLUME CHIRAL GAP SCALING AT m/g = 0
# =============================================================================

def _build_sparse_pbc_gap(N: int, nf: int, m: float = 0.0, g: float = 1.0, a: float = 1.0) -> dict[str, Any]:
    """Build exact sparse PBC staggered Schwinger Hamiltonian and compute lowest 4 eigenvalues."""
    t0 = time.time()
    n_occ = N // 2
    single_basis = list(itertools.combinations(range(N), n_occ))
    idx_single = {b: i for i, b in enumerate(single_basis)}
    D1 = len(single_basis)

    rows_h: list[int] = []
    cols_h: list[int] = []
    vals_h: list[float] = []
    mass_diag = np.zeros(D1, dtype=float)
    q_site1 = np.zeros((N, D1), dtype=float)

    for col, occ in enumerate(single_basis):
        occ_set = set(occ)
        m_val = 0.0
        for k in range(N):
            n_k = 1.0 if k in occ_set else 0.0
            st = 1.0 if (k % 2 == 0) else -1.0
            q_site1[k, col] = n_k - 0.5 * (1.0 - st)
            m_val += st * n_k
        mass_diag[col] = m_val

        for k in range(N):
            kn = (k + 1) % N
            if (kn in occ_set) and (k not in occ_set):
                lst = list(occ)
                pos_rem = lst.index(kn)
                lst.pop(pos_rem)
                ins = 0
                while ins < len(lst) and lst[ins] < k:
                    ins += 1
                lst.insert(ins, k)
                sign = (-1.0) ** (pos_rem + ins)
                row = idx_single[tuple(lst)]
                rows_h.append(row)
                cols_h.append(col)
                vals_h.append(-0.5 * sign / a)
            if (k in occ_set) and (kn not in occ_set):
                lst = list(occ)
                pos_rem = lst.index(k)
                lst.pop(pos_rem)
                ins = 0
                while ins < len(lst) and lst[ins] < kn:
                    ins += 1
                lst.insert(ins, kn)
                sign = (-1.0) ** (pos_rem + ins)
                row = idx_single[tuple(lst)]
                rows_h.append(row)
                cols_h.append(col)
                vals_h.append(-0.5 * sign / a)

    H_hop1 = sp.csr_matrix((vals_h, (rows_h, cols_h)), shape=(D1, D1), dtype=np.float64)
    H_mass1 = sp.diags(mass_diag, format="csr")

    if nf == 1:
        D = D1
        L_cum = np.cumsum(q_site1, axis=0)
        L_zero = L_cum - np.mean(L_cum, axis=0, keepdims=True)
        E_diag = 0.5 * (g**2) * a * np.sum(L_zero**2, axis=0)
        H = H_hop1 + m * H_mass1 + sp.diags(E_diag, format="csr")
    else:
        D = D1 * D1
        I1 = sp.eye(D1, format="csr")
        H_hop = sp.kron(H_hop1, I1, format="csr") + sp.kron(I1, H_hop1, format="csr")
        H_mass = sp.kron(H_mass1, I1, format="csr") + sp.kron(I1, H_mass1, format="csr")
        L_cum1 = np.cumsum(q_site1, axis=0)
        L_zero1 = L_cum1 - np.mean(L_cum1, axis=0, keepdims=True)
        norm2 = np.sum(L_zero1**2, axis=0)
        cross = L_zero1.T @ L_zero1
        E_mat = 0.5 * (g**2) * a * (norm2[:, None] + norm2[None, :] + 2.0 * cross)
        E_diag = E_mat.reshape(D)
        H = H_hop + m * H_mass + sp.diags(E_diag, format="csr")

    if D <= 400:
        evals = la.eigvalsh(H.toarray())[:4]
    else:
        evals = np.sort(spla.eigsh(H, k=4, which="SA", return_eigenvectors=False))

    gap_fs = float(evals[1] - evals[0])
    return {
        "nf": nf,
        "N": N,
        "L_phys": N * a,
        "D": D,
        "m_over_g": m / g,
        "E0": float(evals[0]),
        "E1": float(evals[1]),
        "E2": float(evals[2]),
        "gap_FS": gap_fs,
        "gap_times_L": float(gap_fs * N * a),
        "wall_sec": round(time.time() - t0, 3),
    }


def run_part_42b_chiral_gap_scaling() -> dict[str, Any]:
    """Verify Delta_FS(L) ~ c / L for gapless Nf=2 (SU(2)_1 WZW) vs finite gap mu_1 for Nf=1."""
    nf2_rows = [_build_sparse_pbc_gap(N=N, nf=2, m=0.0, g=1.0, a=1.0) for N in [4, 6, 8]]
    nf1_rows = [_build_sparse_pbc_gap(N=N, nf=1, m=0.0, g=1.0, a=1.0) for N in [4, 6, 8, 10]]

    for r in nf2_rows + nf1_rows:
        print(
            f"  [4.2B] Nf={r['nf']} N={r['N']:2d} (D={r['D']:4d}) | "
            f"gap_FS={r['gap_FS']:.5f} | gap*L={r['gap_times_L']:.5f} ({r['wall_sec']:.2f}s)",
            flush=True,
        )

    def _fit_inv_L(rows: list[dict[str, Any]]) -> dict[str, Any]:
        Ls = np.array([r["L_phys"] for r in rows], dtype=float)
        Gs = np.array([r["gap_FS"] for r in rows], dtype=float)
        slope, intercept = np.polyfit(np.log(Ls), np.log(Gs), 1)
        pred = slope * np.log(Ls) + intercept
        r2_pow = 1.0 - float(np.sum((np.log(Gs) - pred) ** 2)) / max(
            float(np.sum((np.log(Gs) - np.mean(np.log(Gs))) ** 2)), 1e-15
        )
        X = np.column_stack([np.ones_like(Ls), 1.0 / Ls])
        beta_lin, *_ = np.linalg.lstsq(X, Gs, rcond=None)
        pred_lin = X @ beta_lin
        r2_lin = 1.0 - float(np.sum((Gs - pred_lin) ** 2)) / max(
            float(np.sum((Gs - np.mean(Gs)) ** 2)), 1e-15
        )
        return {
            "power_law_exponent_beta": float(-slope),
            "power_law_r2": float(r2_pow),
            "linear_invL_gap_inf": float(beta_lin[0]),
            "linear_invL_slope_c1": float(beta_lin[1]),
            "linear_invL_r2": float(r2_lin),
        }

    ratchet_check = []
    for nf, N in [(1, 4), (1, 6), (1, 8), (2, 4)]:
        sys_d = p3_1._build_pbc_schwinger_ed(N=N, nf=nf, m=0.0, g=1.0, a=1.0)
        p_vals = [0.005, 0.01, 0.02, 0.05, 0.1, 0.2]
        p_rows = [p3_1._run_w1a_ratchet_protocol(sys_d, p=p, gamma=0.6) for p in p_vals]
        alpha, r2 = p3_1._fit_power_law(p_vals, [r["peak_abs_Q5"] for r in p_rows])
        ratchet_check.append(
            {
                "nf": nf,
                "N": N,
                "D": sys_d["D"],
                "gap_FS": sys_d["gap"],
                "alpha_neg_slope": alpha,
                "r2": r2,
                "q5_inf_p200": p_rows[-1]["q5_inf"],
                "max_unital_err": max(r["unital_err"] for r in p_rows),
            }
        )

    return {
        "nf2_chiral_m0": nf2_rows,
        "nf1_chiral_m0": nf1_rows,
        "nf2_scaling_fit": _fit_inv_L(nf2_rows),
        "nf1_scaling_fit": _fit_inv_L(nf1_rows),
        "theoretical_nf1_schwinger_mass_mu1": float(1.0 / math.sqrt(math.pi)),
        "ratchet_m0_scaling": ratchet_check,
    }


def main() -> None:
    t0 = time.time()
    print("=" * 92)
    print("PHASE 4 TRACK 4.2: ADIABATIC CONTINUUM SWEEP (L=4,6; M=1..2) & 1/L CHIRAL GAP SCALING")
    print("Provenance (Hard Rule #0): Crediting @WhatMatMeans | frontier_calls == 0")
    print("=" * 92, flush=True)

    print("\n[PART 4.2B] EXACT SPARSE 1/L FINITE-VOLUME CHIRAL GAP SCALING (m/g = 0)", flush=True)
    res_42b = run_part_42b_chiral_gap_scaling()
    print(
        f"  Nf=2 m=0 fit: beta={res_42b['nf2_scaling_fit']['power_law_exponent_beta']:.3f} "
        f"(R2={res_42b['nf2_scaling_fit']['power_law_r2']:.4f}), "
        f"gap_inf={res_42b['nf2_scaling_fit']['linear_invL_gap_inf']:.4f} (gapless CFT -> 0)"
    )
    print(
        f"  Nf=1 m=0 fit: beta={res_42b['nf1_scaling_fit']['power_law_exponent_beta']:.3f} "
        f"(R2={res_42b['nf1_scaling_fit']['power_law_r2']:.4f}), "
        f"gap_inf={res_42b['nf1_scaling_fit']['linear_invL_gap_inf']:.4f} "
        f"(vs exact mu_1={res_42b['theoretical_nf1_schwinger_mass_mu1']:.4f})",
        flush=True,
    )

    print("\n[PART 4.2A] MULTI-CYCLE ADIABATIC CONTINUUM SWEEP (T_cycle=8.0, M=1..2, L=4.0 & 6.0)", flush=True)
    res_42a = run_part_42a_adiabatic_continuum(workers=6)

    for vol_key, ext in [("L_phys = 4.0", res_42a["extrapolations_L4"]), ("L_phys = 6.0", res_42a["extrapolations_L6"])]:
        print(f"\n--- {vol_key} ADIABATIC CONTINUUM EXTRAPOLATIONS (m/g=0.25, theta=pi, T_cycle=8.0) ---")
        for m_tag in ["M1", "M2"]:
            for name in [
                "nf2_iv_el_per_pair",
                "nf1_is_el_per_pair",
                "screening_ratio_nf1_over_nf2_iv",
                "screening_ratio_nf2_is_over_nf2_iv",
            ]:
                e = ext[m_tag][name]
                print(
                    f"  [{m_tag}] {name:34s}: vals={[round(v, 4) for v in e['y_vals']]} "
                    f"| O(a^2)={e['fit_Oa2_c0']:.4f} | Rich={e['richardson_finest_Oa2_c0']:.4f}"
                )

    out_path = _THIS_DIR / "p4_2_results.json"
    payload = {
        "provenance": "Inspired by and crediting @WhatMatMeans (Hard Rule #0)",
        "wall_seconds": round(time.time() - t0, 2),
        "part_42a_adiabatic_continuum": res_42a,
        "part_42b_chiral_gap_scaling": res_42b,
    }
    out_path.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"\n[DONE] Saved -> {out_path} (total wall: {payload['wall_seconds']:.1f}s)", flush=True)


if __name__ == "__main__":
    main()
