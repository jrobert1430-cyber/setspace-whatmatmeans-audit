---
title: "P3-3A: QPU Asymmetric T1 Readout, |2> Leakage & IBM Heron Heavy-Hex SWAP Stress"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/quantum-hardware
---

# P3-3A: QPU Asymmetric $T_1$ Readout, $|2\rangle$ Leakage & IBM Heron Heavy-Hex SWAP Stress

> **Provenance (Hard Rule #0):** Originating from the *"Setspace extension of the Standard Model"* schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]]. Extends [[P2_2A_QPU_Realistic_Noise_and_Hardware_Pack]] and [[W2A_MCMR_OpenQASM3_Power_Gate]]. Strictly dry-run (`submit_to_cloud = False`, zero paid QPU spend).

## Epistemic Verdict: `SURVIVES (TOPOLOGY & LEAKAGE BOUNDED)`
- **Quantinuum H2-1 (All-to-All, `0` SWAPs):** Survives the full combined hardware stack (Depol + $T_1/T_2$ + ZZ + $\pm 2\%$ over-rotation + asymmetric $T_1$ readout + $L_1=10^{-4}$ qutrit leakage) across all $M=1..4$ with massive Gate 0D headroom (`SNR_LA = 71.2 -> 22.3σ` at `+2%` rot; `0.73%` M4 leakage).
- **IBM Heron Heavy-Hex (Explicit SWAP-Routed):** Optimal degree-3 hub placement (`3` SWAPs/cycle, `135` CZs at `M=4`) is **mandatory** — naive linear layout (`7` SWAPs/cycle, `183` CZs) fails Gate 0D by `M=2` (`4.49σ`). With hub layout at $L_1 = 10^{-3}$, Heron passes Gate 0D through `M=3` (`5.10σ`, `4.91%` leakage; boosted to `7.95σ` / `6.55σ` at `M4` by Full-LRU). At elevated $L_1 = 3\times 10^{-3}$, raw Heron drops to `4.08σ` at `M3` (`11.33%` leakage) and requires heralded erasure (`5.62σ`) to clear $5\sigma$.

---

## 1. Explicit Heavy-Hex SWAP Routing Overhead (`M = 1..4`)
| Topology / Layout | Cycle-1 Logical 2Q | SWAPs/Cyc | Cycle-1 Routed 2Q | `M=4` Total 2Q | `M=4` 2Q Depth |
| :--- | :---: | :---: | :---: | :---: | :---: |
| `all_to_all_h2_1` | `21` | `0` | `21` | `84` | `60` |
| `heron_unrouted_logical` | `27` | `0` | `27` | `108` | `84` |
| `heron_optimal_hub_setspace` | `27` | `3` | `36` | `135` | `111` |
| `heron_linear_chain_setspace` | `27` | `7` | `48` | `183` | `143` |

## 2. Full Stack Qutrit $|2\rangle$ Leakage + Asymmetric $T_1$ Readout + SWAP Routing (`traj=4096, N_shots=4096`)
| Hardware Profile | `M=1 SNR` | `M=2 SNR` | `M=3 SNR` | `M=4 SNR` | `M=3 M3-SNR` | `M=4 Leak%` | Gate 0D (`M=3`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `H2-1 Full (+2% rot, L1=1e-4)` | `71.19` | `31.29` | `35.52` | `22.33` | `35.56` | `0.73%` | **`PASS`** |
| `H2-1 Full (-2% rot, L1=1e-4)` | `66.23` | `35.92` | `33.67` | `17.54` | `33.71` | `0.73%` | **`PASS`** |
| `H2-1 Full + Erasure (L1=1e-4)` | `78.87` | `50.65` | `30.71` | `34.63` | `30.71` | `0.66%` | **`PASS`** |
| `Heron Hub (L1=0 exact abl)` | `13.60` | `7.97` | `5.77` | `4.49` | `5.77` | `0.00%` | **`PASS`** (`M4 < 5σ`) |
| `Heron Hub (L1=1e-3)` | `14.01` | `7.60` | `5.10` | `5.35` | `5.06` | `4.91%` | **`PASS`** |
| `Heron Hub (L1=1e-3, FullLRU)` | `14.01` | `7.81` | `7.95` | `6.55` | `7.98` | `2.44%` | **`PASS`** |
| `Heron Hub (L1=3e-3)` | `10.67` | `5.99` | `4.08` | `2.08` | `4.10` | `11.33%` | `FAIL` (`< 5σ`) |
| `Heron Hub (L1=3e-3, Erasure)` | `12.77` | `8.08` | `5.62` | `5.51` | `5.60` | `11.89%` | **`PASS`** |
| `Heron Linear (L1=1e-3)` | `10.07` | `4.49` | `3.29` | `2.41` | `3.27` | `4.54%` | **`FAIL`** |

## 3. Controls & Dry-Run Submission Pack (`submit_to_cloud = False`)
- `C0` depol parity vs P2-2A (`< 0.03`), noiseless ideal (`Delta_LA = 0.958..0.898`), `U=I` null (`H2-1 = 0.22, Heron = 0.0`), and cross-engine `L1=0` exact vs qutrit MC parity (`max |diff| = 0.0132 <= MC SE 0.0269`): all **`PASS`**.
- Dry-run pack (`p3_3a_hardware_submission_pack.py`) emitted `p3_3a_heron_routed_M3.qasm` (`102` native CZs) and passed end-to-end M3 self-test (`PASS`).
