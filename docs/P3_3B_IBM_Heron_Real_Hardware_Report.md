---
title: "P3-3B: Real IBM Heron r2 (ibm_fez) Hardware Execution of Setspace Page-Wootters MCMR Protocol"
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

# P3-3B: Real IBM Heron r2 (`ibm_fez`) Hardware Execution

> **Provenance (Hard Rule #0):** Originating from the *"Setspace extension of the Standard Model"* schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]]. Directly executes [[P3_3A_QPU_Heron_SWAP_and_Leakage_Stress]] on real 156-qubit superconducting silicon.

## Experimental Execution Metadata
- **Backend:** `ibm_fez` (`156`-qubit IBM Heron r2, native `cz` + `measure_reset` dynamic circuits)
- **IBM Quantum Job ID:** `dcea25l97ukc738s8ig0` (IBM Quantum Open Plan, **\$0** cost)
- **Batch Size:** `7` circuits $\times$ `4,096` shots = **`28,672` total shots** (`14.82s` total wall time)
- **Measured Readout Calibration (`cal_all0`, `cal_all1`):** $P(0|1) = 0.0183$ (`1.83%`), $P(1|0) = 0.0109$ (`1.09%`) — directly confirming asymmetric $T_1$ readout relaxation (`1.68×`) on real hardware.
- **Raw Data:** `qpu/heron_real_hardware_results.json` (lossless joint `(c_hist, a_hist, m_final)` counts; zero credentials).

---

## Real Silicon Results (`ibm_fez`, `N_shots = 4096` per circuit)

| Circuit | $M$ | Native `CZ` | `a_last` Raw $\Delta_{LA}$ (`SNR`) | `a_last` M3 $\Delta_{LA}$ (`SNR`) | `a_any` Raw $\Delta_{LA}$ (`SNR`) | `a_any` M3 $\Delta_{LA}$ (`SNR`) | Verdict |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `hub_setspace_M1` | `1` | `34` | `+0.7472` (`73.2σ`) | **`+0.7928` (`73.2σ`)** | `+0.7472` (`73.2σ`) | **`+0.7928` (`73.2σ`)** | **`PASS` (`> 5σ`)** |
| `hub_setspace_M2` | `2` | `67` | `+0.1942` (`14.3σ`) | **`+0.2062` (`14.3σ`)** | `+0.4908` (`30.2σ`) | **`+0.5367` (`30.2σ`)** | **`PASS` (`> 5σ`)** |
| `hub_setspace_M3` | `3` | `100` | `+0.1630` (`15.7σ`) | **`+0.1731` (`15.7σ`)** | `+0.4305` (`19.0σ`) | **`+0.5120` (`18.8σ`)** | **`PASS` (`> 5σ`)** |
| `hub_null_c1_M3` | `3` | `115` | `+0.0133` (**`0.46σ`**) | `+0.0289` (**`0.46σ`**) | `-0.1158` (neg.) | `-0.1081` (neg.) | **`NULL PASS`** |
| `linear_setspace_M3` | `3` | `136` | `+0.0604` (`6.50σ`) | `+0.0644` (`6.50σ`) | `+0.1300` (`5.87σ`) | `+0.1679` (`5.85σ`) | **3.3× degraded** |

---

## Key Experimental Findings
1. **Multi-Cycle Page–Wootters Clock Invariant Verified on Real Silicon:** `hub_setspace` clears Gate 0D (`> 5σ`) across all three MCMR cycles (`M = 1, 2, 3`), reaching **`15.7σ` (`a_last`) / `18.8σ` (`a_any`, M3)** at `M = 3` (`100` native `CZ` gates + `6` mid-circuit resets).
2. **Null Control Confirmed (`+0.46σ`):** Breaking the Setspace $c \leftrightarrow a$ lock (`hub_null_c1_M3`) collapses the `a_last` contrast to statistically zero (`+0.0133`, `0.46σ`) and flips `a_any` negative (`-0.1158`), ruling out readout/crosstalk artifacts.
3. **Heavy-Hex Hub vs. Linear Layout Confirmed Experimentally:** On the exact same `ibm_fez` processor in the exact same job batch, degree-3 hub placement (`100` CZs) delivers **`3.31×` larger raw contrast** (`+0.4305` vs `+0.1300`, `3.05×` M3) and **`3.21×` higher SNR** (`18.8σ` vs `5.85σ`) than the naive linear layout (`136` CZs).
4. **Honest Scope:** This validates the 7-qubit quantum-information kinematics (`W1B` Corollary 1) and heavy-hex routing physics on real superconducting hardware; it does not test 4D Standard Model physics or 1+1D Schwinger quark screening.
