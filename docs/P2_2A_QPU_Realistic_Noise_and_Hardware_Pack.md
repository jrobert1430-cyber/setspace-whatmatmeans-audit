---
title: "P2-2A: QPU Realistic Noise Stress Test & Dry-Run Hardware Submission Pack"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/quantum-computing
  - topic/nisq
---

# P2-2A: QPU Realistic Noise Stress Test & Dry-Run Hardware Submission Pack

> **Provenance (Hard Rule #0):** Originating from the *"Setspace extension of the Standard Model"* schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]]. Extends [[W2A_MCMR_OpenQASM3_Power_Gate]] beyond depolarizing noise.

## Epistemic Verdict
- **Verdict:** **`SURVIVES` Gate 0D** (`SNR_LA >= 2.0` at $N_{\mathrm{shots}} = 4096$ for $M = 1..4$) under combined realistic hardware noise (**Depolarizing + $T_1/T_2$ MCMR idle damping + Coherent ZZ crosstalk + $\pm 2\%$ systematic over-rotation**).
- **Primary Hardware Oracle:** **Quantinuum H2-1** (all-to-all QCCD, exact `21 MS/cycle`, zero SWAP routing overhead, `SNR_LA = 77.7 -> 21.9` across $M=1..4$).
- **Cloud Spend Guard:** Strictly local / dry-run (`submit_to_cloud = False`, zero paid QPU submissions).

---

## 1. Scripts & Positive Control C0
- **Stress-Test Simulator:** `p2_2a_qpu_realistic_noise_stress.py` (exact 7-qubit $128 \times 128$ density-matrix evolution).
- **Dry-Run Submission Pack:** `p2_2a_hardware_submission_pack.py` (validates `wave2a_setspace_mcmr.qasm` + pre-registered statistical estimator).
- **Control C0 (Depolarizing-Only Reproduction):** Exact match (`< 0.03`) to [[W2A_MCMR_OpenQASM3_Power_Gate]] across $M=1..4$:
  - Quantinuum H2-1: `SNR_LA = 87.39 / 51.06 / 37.75 / 27.34`
  - IBM Heron (logical 27 CNOT/cyc): `SNR_LA = 23.90 / 14.69 / 10.65 / 8.05`

---

## 2. Combined Realistic Hardware Noise Profiles ($N_{\mathrm{shots}} = 4096$)

| Combined Profile (Depol + $T_1/T_2$ + ZZ + Over-Rot) | $M=1$ `SNR_LA` ($\Delta_{\mathrm{LA}}$) | $M=2$ `SNR_LA` ($\Delta_{\mathrm{LA}}$) | $M=3$ `SNR_LA` ($\Delta_{\mathrm{LA}}$) | $M=4$ `SNR_LA` ($\Delta_{\mathrm{LA}}$) | $M=3$ `SNR_Q2` | Gate 0D |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **H2-1** (`+1%` rot, $5\times 10^{-4}$ ZZ, $T_1=10\mathrm{s}, T_2=1\mathrm{s}$) | 77.29 (0.9100) | 43.87 (0.7708) | 31.32 (0.7834) | 22.63 (0.7601) | 51.79 | **PASS** |
| **H2-1** (`+2%` rot, $10^{-3}$ ZZ, $T_1=10\mathrm{s}, T_2=1\mathrm{s}$) | 77.71 (0.9113) | 43.44 (0.7680) | 30.70 (0.7761) | 21.93 (0.7510) | 51.82 | **PASS** |
| **H2-1** (`-2%` rot, $10^{-3}$ ZZ, $T_1=10\mathrm{s}, T_2=1\mathrm{s}$) | 74.68 (0.8967) | 43.23 (0.7590) | 31.49 (0.7760) | 23.30 (0.7594) | 51.83 | **PASS** |
| **Heron*** (`+1%` rot, $10\mathrm{kHz}$ ZZ, $T_1=200\mu\mathrm{s}, T_2=150\mu\mathrm{s}$) | 20.17 (0.7545) | 11.76 (0.5569) | 8.44 (0.5070) | 6.29 (0.4397) | 30.75 | **PASS*** |
| **Heron*** (`+2%` rot, $20\mathrm{kHz}$ ZZ, $T_1=200\mu\mathrm{s}, T_2=150\mu\mathrm{s}$) | 19.99 (0.7480) | 11.48 (0.5352) | 8.23 (0.4867) | 5.97 (0.4189) | 30.72 | **PASS*** |

*\*See Gate 3 IBM Heron Heavy-Hex Topology Caveat below.*

### Exact Gate 0D Breakdown Thresholds ($\min_{M=1..3}\mathrm{SNR}_{\mathrm{LA}} = 2.0$)
- **Uniform Coherent ZZ Crosstalk:** $\max\theta_{ZZ} = 0.2442\,\mathrm{rad}$ (H2-1), $0.2041\,\mathrm{rad}$ (Heron).
- **MCMR Idle-Window ZZ Robustness:** Because the no-jump Setspace branch ($k_-=0$) returns `m[0..3]` to the $Z$-basis eigenstate $|1010\rangle$ before MCMR, pure $Z/ZZ$ phase accumulation during MCMR leaves $L(M\mid k_-=0)$ invariant ($\max\theta_{ZZ,\mathrm{MCMR}} > 2.0\,\mathrm{rad}$). Under extreme MCMR ZZ ($0.60\,\mathrm{rad}$), uniform XY4 actually *degrades* $\Delta_{\mathrm{LA}}$ (`0.4858 -> 0.4031`), whereas bipartite staggered echo preserves $\Delta_{\mathrm{LA}} = 0.4846$.
- **Systematic Over-Rotation:** $\max\epsilon_{\mathrm{rot}} = +39.01\% / -43.06\%$ (H2-1); $+25.65\% / -11.46\%$ (Heron).
- **MCMR Coherence Headroom:** $\min(T_2 / t_{\mathrm{MCMR}}) = 1.86$ (H2-1, actual `200.0`, **107.6×** headroom); `6.97` (Heron, actual `125.0`, **17.9×** headroom).

---

## 3. Gate 3 Blind-Critic Disclosures (Mandatory Hardware Caveats)
1. **IBM Heron Heavy-Hex SWAP-Routing Omission (P1):** `wave2a_setspace_mcmr.qasm` applies `cx m[0], m[2]` 6×/cycle. Because IBM Heron's heavy-hex lattice is bipartite (no 3-cycles), `m[0]` and `m[2]` cannot be mutually adjacent with `m[1]`; real IBM Heron execution requires SWAP routing (~12–18 additional physical 2Q gates/cycle beyond the logical `27 CNOTs/cyc`), which is omitted from the Heron simulation. **Quantinuum H2-1** (all-to-all QCCD connectivity, `21 MS/cyc`) has zero routing overhead and is therefore the primary pre-registered hardware target.
2. **Noise-Model Idealizations:**
   - Heron 2Q over-rotation models CR/ECR `ZX(π/2)` rather than Heron r2's native `CZ` (`ZZ`) over-rotation.
   - Readout/reset noise is modeled symmetrically ($P(0|1) = P(1|0)$) rather than asymmetric $T_1$-biased `|1> -> |0>` readout (which can slightly bias `a_t == '00'` post-selection).
   - Transmon $|2\rangle$ leakage, non-Markovian $1/f$ flux noise during idle windows, and coherent $\epsilon_{\mathrm{rot}}$ drift inside the $\pm 20\%$ systematic error band are omitted.
3. **Dry-Run Submission Budget:** `6` circuits (`setspace` + `null_c1` for $M=1..3$) $\times 4096$ shots = `24,576` total shots (`submit_to_cloud = False`). Synthetic 4096-shot estimator reproduced analytic `SNR_LA` cleanly (`H2-1: 75.41 / 45.18 / 28.73`).
