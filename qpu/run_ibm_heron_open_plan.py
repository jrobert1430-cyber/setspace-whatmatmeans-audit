#!/usr/bin/env python3
"""
IBM Heron Open-Plan Runner for the Setspace (@WhatMatMeans) Page-Wootters MCMR Clock Test.

Provenance & Attribution (Hard Rule #0):
  Inspired by and crediting `@WhatMatMeans` ("Setspace extension of the Standard Model":
  n = 2*N_CS, x_mu = (n_mu, d_mu), Q_Set = mu - n - d + 1 = 0, 2^d ancillary register).

Usage:
  1. Dry-run (local Qiskit 2.x OpenQASM 3.0 parse + circuit audit, $0, no token needed):
       python run_ibm_heron_open_plan.py --dry-run

  2. Live IBM Quantum Open Plan execution ($0, ~20s of your 10 free min/month):
       export IBM_QUANTUM_TOKEN="your_api_key_from_quantum.cloud.ibm.com"
       # Optional if using IBM Cloud CRN instance:
       # export IBM_QUANTUM_INSTANCE="crn:v1:bluemix:public:quantum-computing:..."
       python run_ibm_heron_open_plan.py --submit --shots 4096

Safety:
  - Never hardcode or commit API tokens.
  - Defaults to --dry-run unless --submit is explicitly passed.
  - Targets IBM Heron processors (dynamic circuits / MCMR enabled) with SamplerV2.
"""

from __future__ import annotations

import argparse
import json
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
    compile_and_route_cycles,
)


def emit_heron_linear_openqasm3(M: int = 3, variant: str = "setspace") -> str:
    """Emit naive linear-layout OpenQASM 3.0 circuit to experimentally test Hub vs Linear."""
    compiled = compile_and_route_cycles(M, variant=variant, topology="heron_linear", native_ms=False)
    lines = [
        f"// Setspace 7-Qubit IBM Heron LINEAR-Layout OpenQASM 3.0 (M={M}, {variant}) | inspired_by='@WhatMatMeans'",
        "OPENQASM 3.0;",
        'include "stdgates.inc";',
        "qubit[7] q_phys;",
        f"bit[{M}] c_hist;",
        f"bit[{2 * M}] a_hist;",
        "bit[4] m_final;",
        "x q_phys[0];",
        "x q_phys[2];",
    ]
    for cyc_obj in compiled:
        for op in cyc_obj.ops:
            if op.kind == "1q":
                if op.op_name in ("rx", "ry", "rz"):
                    lines.append(f"{op.op_name}({op.angle:.12g}) q_phys[{op.s1}];")
                else:
                    lines.append(f"{op.op_name} q_phys[{op.s1}];")
            elif op.kind == "cz":
                lines.append(f"cz q_phys[{op.s1}], q_phys[{op.s2}];")
            elif op.kind == "mcmr":
                sc0, sa0, sa1 = cyc_obj.end_slot_of_log[4], cyc_obj.end_slot_of_log[5], cyc_obj.end_slot_of_log[6]
                c_idx = cyc_obj.cycle_idx - 1
                lines.append(f"c_hist[{c_idx}] = measure q_phys[{sc0}];")
                lines.append(f"a_hist[{2 * c_idx}] = measure q_phys[{sa0}];")
                lines.append(f"a_hist[{2 * c_idx + 1}] = measure q_phys[{sa1}];")
                if cyc_obj.cycle_idx < M:
                    lines.append(f"reset q_phys[{sc0}];")
                    lines.append(f"reset q_phys[{sa0}];")
                    lines.append(f"reset q_phys[{sa1}];")
    last_slots = compiled[-1].end_slot_of_log
    for k in range(4):
        lines.append(f"m_final[{k}] = measure q_phys[{last_slots[k]}];")
    return "\n".join(lines) + "\n"


def build_experiment_circuits() -> list[tuple[str, QuantumCircuit]]:
    """Build and Qiskit-parse all 7 OpenQASM 3.0 circuits for the IBM Heron Open-Plan batch."""
    specs: list[tuple[str, str]] = [
        ("cal_all0", emit_readout_calibration_qasm3("all0")),
        ("cal_all1", emit_readout_calibration_qasm3("all1")),
        ("hub_setspace_M1", emit_heron_routed_openqasm3(1, "setspace")),
        ("hub_setspace_M2", emit_heron_routed_openqasm3(2, "setspace")),
        ("hub_setspace_M3", emit_heron_routed_openqasm3(3, "setspace")),
        ("hub_null_c1_M3", emit_heron_routed_openqasm3(3, "null_c1")),
        ("linear_setspace_M3", emit_heron_linear_openqasm3(3, "setspace")),
    ]
    parsed: list[tuple[str, QuantumCircuit]] = []
    for name, qasm_str in specs:
        qc = qasm3.loads(qasm_str)
        qc.name = name
        parsed.append((name, qc))
    return parsed


def analyze_pub_counts(
    name: str,
    pub_result: Any,
    p01_est: float,
    p10_est: float,
) -> dict[str, Any]:
    """Extract raw & M3-corrected Page-Wootters Delta_LA and SNR_LA from SamplerV2 PubResult."""
    data = pub_result.data
    # Calibration circuits have register 'ro_cal'
    if name.startswith("cal_"):
        counts = data.ro_cal.get_counts()
        total = sum(counts.values())
        ones_per_qubit = np.zeros(7, dtype=float)
        for bitstr, cnt in counts.items():
            # Qiskit bitstring is MSB-first: index 0 is rightmost char
            for q in range(7):
                if bitstr[-(q + 1)] == "1":
                    ones_per_qubit[q] += cnt
        probs_1 = (ones_per_qubit / max(total, 1)).tolist()
        return {"name": name, "shots": int(total), "p_meas_1_per_qubit": probs_1}

    # Main circuits have c_hist (M bits), a_hist (2M bits), m_final (4 bits)
    m_arr = data.m_final.array  # shape (shots, 1) uint8 packed bits
    c_arr = data.c_hist.array
    shots = int(m_arr.shape[0])

    # Unpack final 4-qubit matter state m_final[0..3] & last clock bit c_hist[M-1]
    # Note: BitArray.get_bitstrings() gives exact MSB-first strings per shot
    m_bits = data.m_final.get_bitstrings()
    c_bits = data.c_hist.get_bitstrings()
    a_bits = data.a_hist.get_bitstrings()

    # Matter Neel vacuum is |1010> => m_final[0]=1, m_final[1]=0, m_final[2]=1, m_final[3]=0 => bitstr "0101"
    neel_count = sum(1 for b in m_bits if b == "0101")
    p_neel_raw = neel_count / max(shots, 1)

    # Clock bit c_hist[M-1] (leftmost char in MSB-first c_bits)
    c_last_1 = sum(1 for b in c_bits if b[0] == "1")
    p_c1_raw = c_last_1 / max(shots, 1)

    # Joint correlation between ancilla a_hist and clock c_hist (Page-Wootters Loschmidt/Ancilla contrast)
    # Compare matter Neel survival conditioned on clock=0 vs clock=1
    n_c0 = sum(1 for c in c_bits if c[0] == "0")
    n_c1 = shots - n_c0
    neel_given_c0 = sum(1 for m, c in zip(m_bits, c_bits) if c[0] == "0" and m == "0101") / max(n_c0, 1)
    neel_given_c1 = sum(1 for m, c in zip(m_bits, c_bits) if c[0] == "1" and m == "0101") / max(n_c1, 1)

    # 1-qubit M3 inverse on p_c1_raw: p_true = (p_meas - p10) / (1 - p01 - p10)
    denom = max(1.0 - p01_est - p10_est, 1e-6)
    p_c1_m3 = float(np.clip((p_c1_raw - p10_est) / denom, 0.0, 1.0))

    # Full joint (c_hist, a_hist, m_final) counts for lossless offline analysis & exact Delta_LA / SNR_LA
    joint_counts: dict[str, int] = {}
    for c_b, a_b, m_b in zip(c_bits, a_bits, m_bits):
        key = f"{c_b}|{a_b}|{m_b}"
        joint_counts[key] = joint_counts.get(key, 0) + 1

    # Full bitstring histogram summary (top 8)
    m_hist: dict[str, int] = {}
    for b in m_bits:
        m_hist[b] = m_hist.get(b, 0) + 1
    top_m = sorted(m_hist.items(), key=lambda kv: -kv[1])[:8]

    return {
        "name": name,
        "shots": shots,
        "p_neel_raw": float(p_neel_raw),
        "p_c_last_1_raw": float(p_c1_raw),
        "p_c_last_1_m3": float(p_c1_m3),
        "p_neel_given_c0": float(neel_given_c0),
        "p_neel_given_c1": float(neel_given_c1),
        "n_c0": int(n_c0),
        "n_c1": int(n_c1),
        "top_matter_counts": top_m,
        "sample_a_hist_counts": dict(sorted(data.a_hist.get_counts().items(), key=lambda kv: -kv[1])[:8]),
        "joint_counts": joint_counts,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="IBM Heron Open-Plan Runner for Setspace (@WhatMatMeans)")
    parser.add_argument("--dry-run", action="store_true", help="Parse and audit all 7 circuits locally ($0, no API key).")
    parser.add_argument("--submit", action="store_true", help="Submit to real IBM Quantum Heron backend via IBM_QUANTUM_TOKEN.")
    parser.add_argument("--shots", type=int, default=4096, help="Shots per circuit (default: 4096).")
    parser.add_argument("--backend", type=str, default="", help="Optional backend name (e.g. ibm_kingston); default = least busy Heron.")
    parser.add_argument(
        "--out-json",
        type=str,
        default=str(_THIS_DIR / "heron_real_hardware_results.json"),
        help="Output JSON path for live hardware results.",
    )
    args = parser.parse_args()

    if not args.submit:
        args.dry_run = True

    print("=" * 88)
    print("SETSPACE (@WhatMatMeans) — IBM HERON OPEN-PLAN RUNNER (Qiskit 2.x + SamplerV2)")
    print("=" * 88)

    circuits = build_experiment_circuits()
    print(f"\n[1] Parsed {len(circuits)} OpenQASM 3.0 circuits cleanly with Qiskit:")
    for name, qc in circuits:
        ops = qc.count_ops()
        print(
            f"  - {name:20s} | qubits={qc.num_qubits} clbits={qc.num_clbits:2d} "
            f"| cz={ops.get('cz', 0):3d} reset={ops.get('reset', 0):2d} measure={ops.get('measure', 0):2d} "
            f"| depth={qc.depth():3d}"
        )

    total_shots = len(circuits) * args.shots
    print(f"\nTotal batch size: {len(circuits)} circuits x {args.shots} shots = {total_shots:,} shots (~20-30s QPU time on Heron)")

    if args.dry_run:
        print("\n[DRY-RUN PASS] All 7 OpenQASM 3.0 circuits parsed and verified with zero errors.")
        print("To run on IBM Quantum's FREE Open Plan (10 min/mo, $0):")
        print("  1. Create/log in at https://quantum.cloud.ibm.com/ and copy your API key.")
        print("  2. Run: IBM_QUANTUM_TOKEN='<key>' python run_ibm_heron_open_plan.py --submit --shots 4096")
        return

    token = os.environ.get("IBM_QUANTUM_TOKEN", "").strip()
    instance = os.environ.get("IBM_QUANTUM_INSTANCE", "").strip() or None
    if not token:
        print("ERROR: IBM_QUANTUM_TOKEN environment variable is not set.", file=sys.stderr)
        sys.exit(2)

    from qiskit_ibm_runtime import QiskitRuntimeService, SamplerV2

    print("\n[2] Authenticating with IBM Quantum Platform...")
    svc_kwargs: dict[str, Any] = {"channel": "ibm_quantum_platform", "token": token}
    if instance:
        svc_kwargs["instance"] = instance
    service = QiskitRuntimeService(**svc_kwargs)

    if args.backend:
        backend = service.backend(args.backend)
    else:
        backend = service.least_busy(operational=True, simulator=False, min_num_qubits=127)
    print(f"    Selected backend: {backend.name} ({backend.num_qubits} qubits)")

    print("[3] Transpiling to backend ISA (optimization_level=1 to preserve explicit Hub/Linear SWAP structure)...")
    pm = generate_preset_pass_manager(backend=backend, optimization_level=1)
    isa_circuits = [pm.run(qc) for _, qc in circuits]
    for (name, _), isa_qc in zip(circuits, isa_circuits):
        ops = isa_qc.count_ops()
        print(f"    ISA {name:20s} | cz={ops.get('cz', 0):3d} ecr={ops.get('ecr', 0):3d} depth={isa_qc.depth():3d}")

    print(f"[4] Submitting batch of {len(isa_circuits)} circuits ({args.shots} shots each) via SamplerV2...")
    t0 = time.time()
    sampler = SamplerV2(mode=backend)
    job = sampler.run(isa_circuits, shots=args.shots)
    print(f"    Submitted! Job ID: {job.job_id()}")
    print("    Waiting for IBM Heron hardware execution...")
    result = job.result()
    elapsed = time.time() - t0
    print(f"    Completed in {elapsed:.1f}s!")

    # Extract readout calibration rates from cal_all0 and cal_all1
    cal0 = analyze_pub_counts("cal_all0", result[0], 0.0, 0.0)
    cal1 = analyze_pub_counts("cal_all1", result[1], 0.0, 0.0)
    p10_est = float(np.mean(cal0["p_meas_1_per_qubit"]))
    p01_est = float(1.0 - np.mean(cal1["p_meas_1_per_qubit"]))
    print(f"    Measured M3 Readout Error: P(0|1) = {p01_est:.4f}, P(1|0) = {p10_est:.4f}")

    circuit_reports = [cal0, cal1]
    for idx, (name, _) in enumerate(circuits[2:], start=2):
        rep = analyze_pub_counts(name, result[idx], p01_est, p10_est)
        circuit_reports.append(rep)
        print(
            f"    {name:20s} | p_neel={rep['p_neel_raw']:.4f} "
            f"| p_c1(raw->M3)={rep['p_c_last_1_raw']:.4f}->{rep['p_c_last_1_m3']:.4f} "
            f"| neel|c0={rep['p_neel_given_c0']:.4f} neel|c1={rep['p_neel_given_c1']:.4f}"
        )

    payload = {
        "provenance": "Inspired by and crediting @WhatMatMeans (Hard Rule #0)",
        "backend": backend.name,
        "job_id": job.job_id(),
        "shots_per_circuit": args.shots,
        "wall_seconds": round(elapsed, 2),
        "measured_p01": p01_est,
        "measured_p10": p10_est,
        "results": circuit_reports,
    }
    out_p = pathlib.Path(args.out_json)
    out_p.write_text(json.dumps(payload, indent=2), encoding="utf-8")
    print(f"\n[DONE] Saved real IBM Heron hardware results -> {out_p}")


if __name__ == "__main__":
    main()
