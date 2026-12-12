# P3-3A Summary: Asymmetric $T_1$ Readout, $|2\rangle$ Leakage & IBM Heron Heavy-Hex SWAP-Routed Stress Test

> **Provenance (Hard Rule #0):** Originating from the *"Setspace extension of the Standard Model"* schematic by **`@WhatMatMeans`**. Strictly dry-run (`submit_to_cloud = False`, zero paid cloud/QPU spend).

## Verdict: `SURVIVES (NARROWED BY TOPOLOGY & LEAKAGE)`
1. **Quantinuum H2-1 (All-to-All Ion Trap, `0` SWAPs, `84` 2Q gates at `M=4`):** Survives the full combined hardware stack (Depol + $T_1/T_2$ + ZZ + $\pm 2\%$ over-rotation + asymmetric $T_1$ readout `0.004/0.002` + $L_1=10^{-4}$ leakage) with massive Gate 0D headroom across all $M=1..4$ (`SNR_LA = 71.2 -> 22.3` at `+2%` rot; `66.2 -> 17.5` at `-2%` rot; `78.9 -> 34.6` with erasure; `M4` leakage `0.73%`).
2. **IBM Heron Heavy-Hex (Explicit SWAP-Routed):**
   - **Topology Penalty Quantified:** Optimal degree-3 hub layout (`heron_optimal_hub`) requires `3` SWAPs/cycle (`135` routed native CZs at `M=4`, depth `111`), whereas a naive linear layout requires `7` SWAPs/cycle (`183` CZs, depth `143`) and collapses below $5\sigma$ by `M=2` (`4.49σ`, `M3=3.29σ`) — proving degree-3 hub placement is mandatory on heavy-hex.
   - **Asymmetric $T_1$ Readout (`p01=0.025, p10=0.008`):** Raw `Delta_LA` at `M=3` drops `0.392 -> 0.377` (and `0.353` at severe `0.050/0.010`), fully restored to `0.406` by M3 confusion-matrix mitigation with preserved `SNR_LA` (`5.8σ` at `M=3`; `4.5σ` at `M=4`, below $5\sigma$ at `M=4`).
   - **$|2\rangle$ Qutrit Leakage (`traj=4096`, $3^7=2187$ Hilbert space):** At realistic transmon $L_1 = 10^{-3}$, `Heron Hub` holds `> 5σ` through `M=3` (`5.10σ`, `4.91%` `M4` leakage), boosted to `7.95σ` (`M3`) / `6.55σ` (`M4`, `2.44%` leakage) by Full-LRU. At elevated $L_1 = 3\times 10^{-3}$, raw `Heron Hub` drops below `5σ` (`4.08σ` at `M3`, `11.33%` leakage), and is rescued back above `5σ` (`5.62σ` / `5.51σ`) by heralded erasure.
3. **Controls & Dry-Run Submission Pack (`submit_to_cloud = False`):**
   - `C0` depolarizing parity vs P2-2A/W2A: `PASS` (`< 0.03`).
   - Noiseless ideal `Delta_LA (M=1..4) = [0.9577, 0.8435, 0.8923, 0.8978]`: `PASS`.
   - `U=I` null control: `H2-1 SNR = 0.22`, `Heron SNR = 0.0` (`FAIL` as expected).
   - Cross-engine `L1=0` exact vs qutrit MC parity: `max |diff| = 0.0132 <= MC SE 0.0269` (`PASS`).
   - Dry-run pack generated `p3_3a_heron_routed_M3.qasm` (`102` native CZs) and passed end-to-end M3 self-test (`PASS`).
