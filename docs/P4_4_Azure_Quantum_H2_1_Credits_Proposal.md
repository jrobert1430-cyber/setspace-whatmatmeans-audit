---
title: "P4-4: Azure Quantum Credits Research Proposal — All-to-All Trapped-Ion Replication (Quantinuum H2-1) of the Setspace Page–Wootters MCMR Clock Invariant"
date: 2026-12-11
type: proposal
status: ready
inspired_by: "@WhatMatMeans"
tags:
  - kind/proposal
  - status/ready
  - topic/setspace
  - topic/quantum-hardware
---

# Azure Quantum Credits Research Proposal (1-Page Technical Pitch)

**Project Title:** *Zero-SWAP Trapped-Ion Verification of Multi-Cycle $\mathbb{Z}$-Graded Page–Wootters Clock Kinematics (`M = 1..6`) on Quantinuum H2-1*  
**Originator Attribution (Hard Rule #0):** Inspired by and crediting **`@WhatMatMeans`** (*"Setspace extension of the Standard Model"*: $n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $Q_{\mathrm{Set}} = \mu - n - d + 1 = 0$, $2^d$ ancillary Hilbert-space register).  
**Public Verification Repository:** https://github.com/jrobert1430-cyber/setspace-whatmatmeans-audit  
**Requested Resource:** Microsoft Azure Quantum Credits — **Quantinuum H2-1** (`1,500–2,500` HQC allocation; ~`32,768` total shots across `8` OpenQASM 3.0 circuits).

---

## 1. Scientific Motivation & Why Quantinuum H2-1 Is Uniquely Required

In our open-source mathematical and experimental audit of the **`@WhatMatMeans`** Setspace framework, we formally isolated the exact minimal parent structure (**`W1B`**, $\mathbb{Z}$-graded isometric dilation with $Q_{\mathrm{Set}} = 0$) and machine-checked all **57 / 57 theorems** in **Lean 4.36** (`W1B_ZGradedDilation_v2.lean`, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`). Corollary 1 of `W1B` predicts a multi-cycle **Page–Wootters mid-circuit measurement and reset (MCMR) clock invariant** ($\Delta_{LA} > 0$, $\mathrm{SNR}_{LA} > 5\sigma$ across $M$ cycles, collapsing to $0\sigma$ when the $c \leftrightarrow a$ lock is broken).

We have already executed this protocol on real 156-qubit superconducting silicon (**IBM Heron r2 `ibm_fez`**, Job ID `dcea25l97ukc738s8ig0`, `28,672` shots, `14.82s`):
- Degree-3 heavy-hex hub placement cleared Gate 0D across **`M = 1, 2, 3`** (`73.2σ -> 30.2σ -> 18.8σ` M3 `a_any`; `15.7σ` `a_last` at `M = 3`, `100` native `CZ` gates + `6` resets).
- Null control (`hub_null_c1_M3`) collapsed cleanly to **`+0.46σ`** (`NULL PASS`).
- Naive linear layout (`136` `CZ`s) suffered **`3.31×` contrast / `3.21×` SNR degradation** (`5.85σ` vs. `18.8σ`), directly exposing the **heavy-hex SWAP-routing bottleneck** (`3` SWAPs/cycle even on an optimal degree-3 hub, `7` SWAPs/cycle on a linear chain).

**Why H2-1:** Superconducting heavy-hex processors hit a SWAP-amplified coherence and $|2\rangle$-leakage wall around `M = 4..5` (`133–166` CZs). Quantinuum's **H2-1** QCCD trapped-ion architecture provides **all-to-all connectivity (`0` SWAPs/cycle)**, native `ZZPhase` gates (~`0.1–0.2%` 2Q error), and high-fidelity MCMR, enabling a direct cross-platform test of:
1. **Depth Extension (`M = 1..6`):** Extending the verified Page–Wootters clock invariant from `M = 3` (`ibm_fez`) to **`M = 6`** (`0` SWAP overhead) and measuring the intrinsic decoherence floor free of routing overhead.
2. **Direct Cross-Architecture Benchmark:** Quantitative `SNR_LA(M)` comparison between all-to-all trapped ions (`H2-1`, `0` SWAPs) and fixed-topology superconducting heavy-hex (`ibm_fez`, `3` SWAPs/cycle hub vs. `7` SWAPs/cycle linear) on the identical OpenQASM 3.0 benchmark.

---

## 2. Experimental Protocol, Controls & Resource Budget

All circuits are 7-qubit OpenQASM 3.0 programs (`m[0..3]` matter + `c[0]` clock + `a[0..1]` ancilla) already validated under our 7-qutrit realistic noise simulator (`p3_3a_qpu_heron_leakage_stress.py`, predicting H2-1 `SNR_LA = 71.2σ -> 22.3σ` across `M = 1..4` with `0.73%` M4 leakage):

| Circuit | Purpose | Cycles ($M$) | 2Q Gates (`0` SWAPs) | Shots | Est. HQCs |
| :--- | :--- | :---: | :---: | :---: | :---: |
| `h2_cal_all0`, `h2_cal_all1` | Asymmetric readout calibration (M3 matrix) | — | `0` | `2 × 2,048` | `~60` |
| `h2_setspace_M1`, `M2`, `M3` | Direct overlap with `ibm_fez` (`dcea25l97ukc738s8ig0`) | `1, 2, 3` | `15, 30, 45` | `3 × 4,096` | `~450` |
| `h2_setspace_M4`, `M5`, `M6` | Post-Heron depth frontier (`M = 4..6`) | `4, 5, 6` | `60, 75, 90` | `3 × 4,096` | `~950` |
| `h2_null_c1_M4`, `h2_null_c1_M6` | Null control ($c \leftrightarrow a$ lock broken; Gate 0D $< 2\sigma$) | `4, 6` | `64, 96` | `2 × 2,048` | `~350` |
| **Total Batch** | **10 circuits (incl. cal + 2 nulls)** | **`1..6`** | **Zero SWAPs** | **`32,768`** | **`~1,810` HQCs** |

*(Dry-run validation on Quantinuum's H2-1E emulator will precede hardware submission to verify exact HQC consumption before spending any QPU credits.)*

---

## 3. Open-Science Deliverables & Readiness

1. **Zero-Friction Readiness:** All OpenQASM 3.0 generators, M3 readout calibration routines, and lossless joint-count (`c_hist | a_hist | m_final`) analyzers are already built, tested, and published under MIT license in `setspace-whatmatmeans-audit`.
2. **Public Artifacts:** Raw shot counts, H2-1 vs. `ibm_fez` cross-platform scaling curves, and an updated preprint crediting **`@WhatMatMeans`** and acknowledging Microsoft Azure Quantum Credits will be published immediately upon execution.
