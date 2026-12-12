#!/usr/bin/env python3
"""
Phase 4 Track 4.1: Real IBM Heron Depth & Mitigation Sweep (M = 3, 4, 5)
with Live Calibration-Pinned Degree-3 Hub Selection, XY4 Dynamical Decoupling,
and Pauli Gate Twirling.

Provenance & Attribution (Hard Rule #0):
  Inspired by and crediting `@WhatMatMeans` ("Setspace extension of the Standard Model":
  n = 2*N_CS, x_mu = (n_mu, d_mu), Q_Set = mu - n - d + 1 = 0, 2^d ancillary register).
  Extends Phase 3 P3-3B (`ibm_fez`, Job dcea25l97ukc738s8ig0, M=1..3 -> 73.2s..18.8s).

Usage:
  1. Dry-run ($0, no API key — tests QASM3 parse for M=3..5, hub subgraph finder on
     37q heavy-hex mock calibration, and SamplerOptions XY4 + Pauli twirling):
       python run_ibm_heron_phase4_sweep.py --dry-run

  2. Live IBM Quantum Open Plan execution ($0, ~30-45s of free 10 min/mo):
       IBM_QUANTUM_TOKEN="<key>" IBM_QUANTUM_INSTANCE="<crn>" \
         python run_ibm_heron_phase4_sweep.py --submit --backend ibm_fez --shots 4096

Safety:
  - Never hardcode, log, or store IBM API keys or CRNs on disk or in git.
  - Defaults to --dry-run unless --submit is explicitly passed.
"""

from __future__ import annotations

import argparse
import json
import math
import os
import pathlib
import sys
import time
from typing import Any

import numpy as np
import qiskit.qasm3 as qasm3
from qiskit import QuantumCircuit
from qiskit.transpiler.preset_passmanagers import generate_preset_pass_manager

_THIS_DIR = pathlib.Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from p3_3a_hardware_submission_pack import (  # noqa: E402
    emit_heron_routed_openqasm3,
    emit_readout_calibration_qasm3,
)
from p3_3a_qpu_heron_leakage_stress import (  # noqa: E402
    LOGICAL_HW_EDGES,
    build_heron_heavy_hex_37q,
)
from run_ibm_heron_open_plan import analyze_pub_counts  # noqa: E402


# =============================================================================
# CALIBRATION-PINNED BEST DEGREE-3 HUB FINDER
# =============================================================================
# Target 7-qubit tree (LOGICAL_HW_EDGES):
#   slot 1 (hub, deg 3) connected to:
#     - slot 0 (leaf, branch len 1)
#     - slot 2 - slot 3 (branch len 2)
#     - slot 4 - slot 5 - slot 6 (branch len 3)

def find_all_hub_embeddings(
    n_qubits: int, edges: list[tuple[int, int]]
) -> list[list[int]]:
    """
    Enumerate every 7-qubit subgraph isomorphic to the Setspace degree-3 hub tree
    LOGICAL_HW_EDGES = ((0,1),(1,2),(2,3),(1,4),(4,5),(5,6)).
    Returns list of layouts where layout[slot] = physical_qubit_id.
    """
    adj: list[set[int]] = [set() for _ in range(n_qubits)]
    for u, v in edges:
        if 0 <= u < n_qubits and 0 <= v < n_qubits and u != v:
            adj[u].add(v)
            adj[v].add(u)

    embeddings: list[list[int]] = []
    for q1 in range(n_qubits):
        nbrs1 = sorted(adj[q1])
        if len(nbrs1) < 3:
            continue
        for q0 in nbrs1:
            for q2 in nbrs1:
                if q2 == q0:
                    continue
                for q4 in nbrs1:
                    if q4 == q0 or q4 == q2:
                        continue
                    for q3 in sorted(adj[q2]):
                        if q3 in (q0, q1, q2, q4):
                            continue
                        for q5 in sorted(adj[q4]):
                            if q5 in (q0, q1, q2, q3, q4):
                                continue
                            for q6 in sorted(adj[q5]):
                                if q6 in (q0, q1, q2, q3, q4, q5):
                                    continue
                                embeddings.append([q0, q1, q2, q3, q4, q5, q6])
    return embeddings


def score_embedding_from_cal(
    layout: list[int],
    cz_err: dict[tuple[int, int], float],
    ro_err: dict[int, float],
    t1_us: dict[int, float],
    t2_us: dict[int, float],
) -> dict[str, Any]:
    """
    Score a 7-qubit degree-3 hub layout using live calibration metrics.
    Lower score is better: weighted sum of CZ errors on the 6 active edges
    (heavier weight on hub-adjacent edges (1,4),(1,2),(4,5) that carry SWAPs),
    readout error on all 7 qubits (2x weight on MCMR slots 4,5,6), and
    coherence penalty (100 / T2_us).
    """
    edge_weights = {
        (0, 1): 1.0,
        (1, 2): 1.5,
        (2, 3): 1.0,
        (1, 4): 2.0,
        (4, 5): 1.5,
        (5, 6): 1.0,
    }
    cz_vals = []
    cz_weighted = 0.0
    for u, v in LOGICAL_HW_EDGES:
        pu, pv = layout[u], layout[v]
        e = cz_err.get((pu, pv), cz_err.get((pv, pu), 0.05))
        cz_vals.append(e)
        cz_weighted += edge_weights[(u, v)] * e

    ro_vals = [ro_err.get(p, 0.05) for p in layout]
    ro_weighted = sum((2.0 if s in (4, 5, 6) else 1.0) * ro_vals[s] for s in range(7))

    t2_vals = [max(t2_us.get(p, 30.0), 5.0) for p in layout]
    t1_vals = [max(t1_us.get(p, 50.0), 5.0) for p in layout]
    coh_pen = sum(1.0 / t2 for t2 in t2_vals)  # ~0.07 for 100us T2

    # Combined dimensionless error budget (lower = better)
    score = 10.0 * cz_weighted + 2.0 * ro_weighted + 0.5 * coh_pen
    return {
        "layout": layout,
        "score": float(score),
        "mean_cz_err": float(np.mean(cz_vals)),
        "max_cz_err": float(np.max(cz_vals)),
        "mean_ro_err": float(np.mean(ro_vals)),
        "min_t1_us": float(np.min(t1_vals)),
        "min_t2_us": float(np.min(t2_vals)),
    }


def select_best_hub_from_backend(backend: Any) -> dict[str, Any]:
    """Extract live calibration from Qiskit BackendV2 target and pick optimal 7q degree-3 hub."""
    target = backend.target
    n_qubits = backend.num_qubits
    edges = list(backend.coupling_map.get_edges())

    cz_err: dict[tuple[int, int], float] = {}
    for gate_name in ("cz", "ecr", "cx"):
        if gate_name in target.operation_names:
            for qargs, props in target[gate_name].items():
                if props is not None and props.error is not None and len(qargs) == 2:
                    cz_err[(int(qargs[0]), int(qargs[1]))] = float(props.error)
            if cz_err:
                break

    ro_err: dict[int, float] = {}
    if "measure" in target.operation_names:
        for qargs, props in target["measure"].items():
            if props is not None and props.error is not None and len(qargs) == 1:
                ro_err[int(qargs[0])] = float(props.error)

    t1_us: dict[int, float] = {}
    t2_us: dict[int, float] = {}
    for q in range(n_qubits):
        qprops = target.qubit_properties[q] if target.qubit_properties else None
        if qprops is not None:
            if qprops.t1 is not None:
                t1_us[q] = float(qprops.t1) * 1e6
            if qprops.t2 is not None:
                t2_us[q] = float(qprops.t2) * 1e6

    embeddings = find_all_hub_embeddings(n_qubits, edges)
    if not embeddings:
        raise RuntimeError(f"No 7-qubit degree-3 hub subgraph found on {backend.name}")

    scored = [score_embedding_from_cal(lay, cz_err, ro_err, t1_us, t2_us) for lay in embeddings]
    scored.sort(key=lambda d: d["score"])
    best = scored[0]
    best["total_candidates"] = len(scored)
    best["median_cz_err_across_candidates"] = float(np.median([s["mean_cz_err"] for s in scored]))
    return best


# =============================================================================
# EXACT PAGE-WOOTTERS DELTA_LA & SNR_LA COMPUTATION (RAW + M3)
# =============================================================================

def compute_pw_delta_snr(
    joint_counts: dict[str, int], p01: float, p10: float
) -> dict[str, float]:
    """
    Compute exact Page-Wootters Loschmidt-Ancilla contrast Delta_LA and SNR_LA
    for both `a_last` (final cycle ancilla pair != 00) and `a_any` (any cycle != 00),
    raw and 1-qubit M3-corrected on the clock/ancilla trigger.
    Matches P3-3B (`P3_3B_IBM_Heron_Real_Hardware_Report.md`) conventions exactly.
    """
    def _eval(mode: str) -> tuple[float, float, float, float]:
        # Condition on a_trig == 1 vs a_trig == 0: measure P(c_last == 1 | a_trig)
        # Wait: in Setspace PW clock, c_last=1 <-> a_last != "00" (or Neel survival contrast)
        # Specifically: P(c_last == 1 | a_trig == 1) - P(c_last == 1 | a_trig == 0)
        n1_c1 = n1_tot = n0_c1 = n0_tot = 0
        for key, cnt in joint_counts.items():
            c_b, a_b, _m_b = key.split("|")
            c_last = 1 if c_b[0] == "1" else 0
            if mode == "a_last":
                # MSB-first: final cycle ancilla bits are leftmost 2 chars of a_b
                a_trig = 1 if a_b[:2] != "00" else 0
            else:
                a_trig = 1 if ("1" in a_b) else 0
            if a_trig == 1:
                n1_tot += cnt
                n1_c1 += cnt * c_last
            else:
                n0_tot += cnt
                n0_c1 += cnt * c_last

        p1 = n1_c1 / max(n1_tot, 1)
        p0 = n0_c1 / max(n0_tot, 1)
        delta_raw = p1 - p0
        se_raw = math.sqrt(
            p1 * (1.0 - p1) / max(n1_tot, 1) + p0 * (1.0 - p0) / max(n0_tot, 1)
        )
        snr_raw = delta_raw / max(se_raw, 1e-12)

        denom = max(1.0 - p01 - p10, 1e-6)
        p1_m3 = float(np.clip((p1 - p10) / denom, 0.0, 1.0))
        p0_m3 = float(np.clip((p0 - p10) / denom, 0.0, 1.0))
        delta_m3 = p1_m3 - p0_m3
        se_m3 = se_raw / denom
        snr_m3 = delta_m3 / max(se_m3, 1e-12)
        return delta_raw, snr_raw, delta_m3, snr_m3

    al_dr, al_sr, al_dm, al_sm = _eval("a_last")
    aa_dr, aa_sr, aa_dm, aa_sm = _eval("a_any")
    return {
        "a_last_delta_raw": float(al_dr),
        "a_last_snr_raw": float(al_sr),
        "a_last_delta_m3": float(al_dm),
        "a_last_snr_m3": float(al_sm),
        "a_any_delta_raw": float(aa_dr),
        "a_any_snr_raw": float(aa_sr),
        "a_any_delta_m3": float(aa_dm),
        "a_any_snr_m3": float(aa_sm),
    }


def build_phase4_circuits() -> list[tuple[str, QuantumCircuit]]:
    """Build all 6 Phase 4 depth-sweep circuits (cal0, cal1, M=3, M=4, M=5, null_c1_M4)."""
    specs: list[tuple[str, str]] = [
        ("cal_all0", emit_readout_calibration_qasm3("all0")),
        ("cal_all1", emit_readout_calibration_qasm3("all1")),
        ("hub_setspace_M3", emit_heron_routed_openqasm3(3, "setspace")),
        ("hub_setspace_M4", emit_heron_routed_openqasm3(4, "setspace")),
        ("hub_setspace_M5", emit_heron_routed_openqasm3(5, "setspace")),
        ("hub_null_c1_M4", emit_heron_routed_openqasm3(4, "null_c1")),
    ]
    parsed: list[tuple[str, QuantumCircuit]] = []
    for name, qasm_str in specs:
        qc = qasm3.loads(qasm_str)
        qc.name = name
        parsed.append((name, qc))
    return parsed


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Phase 4 Track 4.1: IBM Heron M=3..5 Calibration-Pinned + XY4 + Pauli Twirling Sweep"
    )
    parser.add_argument("--dry-run", action="store_true", help="Local audit + mock 37q heavy-hex hub selection ($0).")
    parser.add_argument("--submit", action="store_true", help="Submit to real IBM Heron via IBM_QUANTUM_TOKEN.")
    parser.add_argument("--shots", type=int, default=4096, help="Shots per circuit (default: 4096).")
    parser.add_argument("--backend", type=str, default="ibm_fez", help="Target Heron backend (default: ibm_fez).")
    parser.add_argument(
        "--compare-unmitigated",
        action="store_true",
        default=True,
        help="Also run unmitigated M4 & M5 on the same pinned hub for clean A/B gain measurement.",
    )
    parser.add_argument(
        "--no-compare-unmitigated",
        dest="compare_unmitigated",
        action="store_false",
        help="Skip unmitigated A/B comparison circuits.",
    )
    parser.add_argument(
        "--out-json",
        type=str,
        default=str(_THIS_DIR / "heron_phase4_m4_m5_results.json"),
        help="Output JSON path.",
    )
    args = parser.parse_args()
    if not args.submit:
        args.dry_run = True

    print("=" * 92)
    print("PHASE 4 TRACK 4.1: SETSPACE (@WhatMatMeans) — IBM HERON M=3..5 + XY4 DD + PAULI TWIRLING")
    print("=" * 92)

    circuits = build_phase4_circuits()
    print(f"\n[1] Parsed {len(circuits)} Phase 4 OpenQASM 3.0 circuits cleanly with Qiskit:")
    for name, qc in circuits:
        ops = qc.count_ops()
        print(
            f"  - {name:20s} | qubits={qc.num_qubits} clbits={qc.num_clbits:2d} "
            f"| cz={ops.get('cz', 0):3d} reset={ops.get('reset', 0):2d} measure={ops.get('measure', 0):2d} "
            f"| depth={qc.depth():3d}"
        )

    if args.dry_run:
        # Test degree-3 hub finder on the 37-qubit heavy-hex patch with deterministic synthetic calibration
        n37, e37 = build_heron_heavy_hex_37q()
        rng = np.random.default_rng(42)
        mock_cz = {e: float(rng.uniform(0.002, 0.015)) for e in e37}
        mock_ro = {q: float(rng.uniform(0.008, 0.030)) for q in range(n37)}
        mock_t1 = {q: float(rng.uniform(80.0, 220.0)) for q in range(n37)}
        mock_t2 = {q: float(rng.uniform(60.0, 180.0)) for q in range(n37)}
        embs = find_all_hub_embeddings(n37, e37)
        scored = sorted(
            [score_embedding_from_cal(lay, mock_cz, mock_ro, mock_t1, mock_t2) for lay in embs],
            key=lambda d: d["score"],
        )
        best = scored[0]
        worst = scored[-1]
        print(
            f"\n[2] Mock 37q Heavy-Hex Hub Finder Self-Test: {len(scored)} isomorphic 7q hubs found."
        )
        print(
            f"    Best  hub layout={best['layout']} | mean_cz={best['mean_cz_err']:.4f} "
            f"mean_ro={best['mean_ro_err']:.4f} min_T2={best['min_t2_us']:.1f}us"
        )
        print(
            f"    Worst hub layout={worst['layout']} | mean_cz={worst['mean_cz_err']:.4f} "
            f"mean_ro={worst['mean_ro_err']:.4f} min_T2={worst['min_t2_us']:.1f}us"
        )

        # Verify SamplerOptions configuration
        from qiskit_ibm_runtime.options import SamplerOptions

        opts = SamplerOptions()
        opts.dynamical_decoupling.enable = True
        opts.dynamical_decoupling.sequence_type = "XY4"
        opts.dynamical_decoupling.scheduling_method = "alap"
        opts.dynamical_decoupling.skip_reset_qubits = True
        opts.twirling.enable_gates = True
        opts.twirling.enable_measure = False
        print(
            f"\n[3] SamplerOptions Verified: DD={opts.dynamical_decoupling.enable} "
            f"({opts.dynamical_decoupling.sequence_type}, {opts.dynamical_decoupling.scheduling_method}), "
            f"Twirling(gates={opts.twirling.enable_gates}, measure={opts.twirling.enable_measure})."
        )
        n_total_circs = len(circuits) + (2 if args.compare_unmitigated else 0)
        print(
            f"\n[DRY-RUN PASS] Ready for live IBM Heron Open-Plan execution "
            f"({n_total_circs} circuits x {args.shots} shots = {n_total_circs * args.shots:,} shots, $0)."
        )
        return

    token = os.environ.get("IBM_QUANTUM_TOKEN", "").strip()
    instance = os.environ.get("IBM_QUANTUM_INSTANCE", "").strip() or None
    if not token:
        print("ERROR: IBM_QUANTUM_TOKEN environment variable is not set.", file=sys.stderr)
        sys.exit(2)

    from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2

    print("\n[2] Authenticating with IBM Quantum Platform (in-memory only, zero disk storage)...")
    svc_kwargs: dict[str, Any] = {"channel": "ibm_quantum_platform", "token": token}
    if instance:
        svc_kwargs["instance"] = instance
    service = QiskitRuntimeService(**svc_kwargs)

    backend = service.backend(args.backend) if args.backend else service.least_busy(
        operational=True, simulator=False, min_num_qubits=127
    )
    print(f"    Selected backend: {backend.name} ({backend.num_qubits} qubits)")

    print("[3] Selecting live calibration-pinned best 7-qubit degree-3 hub from backend.target...")
    best_hub = select_best_hub_from_backend(backend)
    pinned_layout = best_hub["layout"]
    print(
        f"    Pinned layout={pinned_layout} (out of {best_hub['total_candidates']} candidates) | "
        f"mean_cz={best_hub['mean_cz_err']:.4f} (median={best_hub['median_cz_err_across_candidates']:.4f}) | "
        f"mean_ro={best_hub['mean_ro_err']:.4f} | min_T1={best_hub['min_t1_us']:.1f}us min_T2={best_hub['min_t2_us']:.1f}us"
    )

    print("[4] Transpiling to backend ISA with pinned initial_layout (optimization_level=1)...")
    pm = generate_preset_pass_manager(
        backend=backend,
        optimization_level=1,
        initial_layout=pinned_layout,
        routing_method="none",
    )
    isa_circuits = [pm.run(qc) for _, qc in circuits]
    for (name, _), isa_qc in zip(circuits, isa_circuits):
        ops = isa_qc.count_ops()
        print(f"    ISA {name:20s} | cz={ops.get('cz', 0):3d} depth={isa_qc.depth():3d}")

    print(f"\n[5] Submitting MITIGATED batch (XY4 DD + Pauli Gate Twirling, {args.shots} shots)...")
    t0 = time.time()
    sampler_mit = SamplerV2(mode=backend)
    sampler_mit.options.dynamical_decoupling.enable = True
    sampler_mit.options.dynamical_decoupling.sequence_type = "XY4"
    sampler_mit.options.dynamical_decoupling.scheduling_method = "alap"
    sampler_mit.options.dynamical_decoupling.skip_reset_qubits = True
    sampler_mit.options.twirling.enable_gates = True
    sampler_mit.options.twirling.enable_measure = False

    job_mit = sampler_mit.run(isa_circuits, shots=args.shots)
    print(f"    Mitigated Job ID: {job_mit.job_id()}")

    job_raw = None
    if args.compare_unmitigated:
        print(f"[6] Submitting UNMITIGATED A/B batch (M4, M5 raw on same pinned hub, {args.shots} shots)...")
        sampler_raw = SamplerV2(mode=backend)
        sampler_raw.options.dynamical_decoupling.enable = False
        sampler_raw.options.twirling.enable_gates = False
        sampler_raw.options.twirling.enable_measure = False
        # isa_circuits[3] is M4, isa_circuits[4] is M5
        job_raw = sampler_raw.run([isa_circuits[3], isa_circuits[4]], shots=args.shots)
        print(f"    Unmitigated Job ID: {job_raw.job_id()}")

    print("    Waiting for IBM Heron hardware results...")
    res_mit = job_mit.result()
    res_raw = job_raw.result() if job_raw is not None else None
    elapsed = time.time() - t0
    print(f"    Completed in {elapsed:.1f}s!")

    cal0 = analyze_pub_counts("cal_all0", res_mit[0], 0.0, 0.0)
    cal1 = analyze_pub_counts("cal_all1", res_mit[1], 0.0, 0.0)
    p10_est = float(np.mean(cal0["p_meas_1_per_qubit"]))
    p01_est = float(1.0 - np.mean(cal1["p_meas_1_per_qubit"]))
    print(f"    Measured Readout Error on Pinned Hub: P(0|1)={p01_est:.4f}, P(1|0)={p10_est:.4f}")

    reports_mit = [cal0, cal1]
    print("\n--- MITIGATED (XY4 + PAULI TWIRLING + CALIBRATION-PINNED HUB) ---")
    for idx, (name, _) in enumerate(circuits[2:], start=2):
        rep = analyze_pub_counts(name, res_mit[idx], p01_est, p10_est)
        rep["pw_metrics"] = compute_pw_delta_snr(rep["joint_counts"], p01_est, p10_est)
        reports_mit.append(rep)
        pw = rep["pw_metrics"]
        print(
            f"  {name:20s} | a_last M3: {pw['a_last_delta_m3']:+.4f} ({pw['a_last_snr_m3']:+5.2f}s) "
            f"| a_any M3: {pw['a_any_delta_m3']:+.4f} ({pw['a_any_snr_m3']:+5.2f}s)"
        )

    reports_raw = []
    if res_raw is not None:
        print("\n--- UNMITIGATED A/B CONTROL (SAME PINNED HUB, NO DD / NO TWIRLING) ---")
        for idx, name in enumerate(["hub_setspace_M4_raw", "hub_setspace_M5_raw"]):
            rep = analyze_pub_counts(name, res_raw[idx], p01_est, p10_est)
            rep["pw_metrics"] = compute_pw_delta_snr(rep["joint_counts"], p01_est, p10_est)
            reports_raw.append(rep)
            pw = rep["pw_metrics"]
            print(
                f"  {name:20s} | a_last M3: {pw['a_last_delta_m3']:+.4f} ({pw['a_last_snr_m3']:+5.2f}s) "
                f"| a_any M3: {pw['a_any_delta_m3']:+.4f} ({pw['a_any_snr_m3']:+5.2f}s)"
            )

    payload = {
        "provenance": "Inspired by and crediting @WhatMatMeans (Hard Rule #0)",
        "backend": backend.name,
        "job_id_mitigated": job_mit.job_id(),
        "job_id_unmitigated": job_raw.job_id() if job_raw is not None else None,
        "pinned_hub": best_hub,
        "mitigation": {
            "dynamical_decoupling": "XY4 (ALAP, skip_reset_qubits=True)",
            "pauli_twirling_gates": True,
            "pauli_twirling_measure": False,
        },
        "shots_per_circuit": args.shots,
        "wall_seconds": round(elapsed, 2),
        "measured_p01": p01_est,
        "measured_p10": p10_est,
        "results_mitigated": reports_mit,
        "results_unmitigated": reports_raw,
    }
    out_p = pathlib.Path(args.out_json)
    out_p.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"\n[DONE] Saved Phase 4 IBM Heron results -> {out_p}")


if __name__ == "__main__":
    main()
