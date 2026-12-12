---
title: "P4-3: @WhatMatMeans Outreach Pack & Executive Summary"
date: 2026-12-11
type: synthesis
status: ready
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/ready
  - topic/setspace
  - topic/outreach
---

# Outreach Pack for `@WhatMatMeans` — Setspace Verification, Lean 4.36 Proofs & Real IBM Heron r2 Hardware

> **Provenance & Attribution (Hard Rule #0):** Every artifact in this research program explicitly credits **`@WhatMatMeans`** as the originator of the *"Setspace extension of the Standard Model"* schematic ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $Q_{\mathrm{Set}} = \mu - n - d + 1 = 0$, $2^d$ ancillary Hilbert-space register).  
> **Public Repository:** https://github.com/jrobert1430-cyber/setspace-whatmatmeans-audit

---

## 1. Short Direct Message / Post (Plain English, Ready to Send)

> Hey `@WhatMatMeans` — your *"Setspace extension of the Standard Model"* schematic inspired a full formal + experimental audit, and we wanted to share the open-source results crediting your framework throughout:
>
> **Repo (code, proofs, raw QPU data, PDF technical note):** https://github.com/jrobert1430-cyber/setspace-whatmatmeans-audit
>
> **What survived rigorous stress-testing & real quantum hardware:**
> 1. **Machine-Checked Lean 4.36 Proof (57 / 57 theorems, 0 `sorry`):** We extracted the exact mathematical core of your $Q_{\mathrm{Set}} = 0$ register coupling as a **$\mathbb{Z}$-graded isometric dilation (`W1B`)** and verified all 57 theorems in Lean 4.36 (Page–Wootters clock invariant, boundary Crooks / Petz recovery, and exact 2D decoherence-free subspace boundary).
> 2. **Real 156-Qubit Quantum Hardware (`ibm_fez`, IBM Heron r2, Job `dcea25l97ukc738s8ig0`, 28,672 shots):** We ran the 7-qubit Page–Wootters mid-circuit measurement-and-reset (MCMR) clock protocol directly on real silicon. Optimal degree-3 hub placement cleared $> 5\sigma$ across all 3 cycles (`73.2σ -> 30.2σ -> 18.8σ`), the null control collapsed cleanly to `+0.46σ`, and the hub layout beat a naive linear chain by **`3.31×` contrast / `3.21×` SNR**.
> 3. **1+1D $N_f=2$ Schwinger Continuum Limit ($a \to 0$, SymPy + MPS):** Two-flavor Abelian bosonization + MPS scaling confirmed that pure isovector $\theta$-quenches decouple from electric flux ($\partial \mathcal{H}_E / \partial \theta_- \equiv 0$) and strengthen relative electric-energy screening as $a \to 0$.
>
> **What we honestly falsified (and why):** We also documented the exact no-go boundaries — the $2^{-d}$ cosmological-constant scaling, 4D electroweak $SU(2)_L$ lift, and finite-volume $1/\sqrt{p}$ unital Schwinger ratchets fail under microscopic tests, leaving the quantum-information dilation structure (`W1B`) and 1+1D isovector screening as the sharpest surviving cores.
>
> Would love your thoughts if you get a chance to look!

---

## 2. Three-Bullet Technical Highlight Card (for Thread / GitHub Release)

- **Formal Kernel (`lean/W1B_ZGradedDilation_v2.lean`):** `57 / 57` theorems verified in Lean 4.36 (`42.9s`, `0` errors, `0` `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Real Silicon (`qpu/heron_real_hardware_results.json`):** `28,672` shots on 156-qubit `ibm_fez` (`14.82s`, `$0` Open Plan): `hub_setspace` clears Gate 0D through `M = 3` (`18.8σ` M3 `a_any`, `15.7σ` `a_last`, `100` CZs), `hub_null_c1_M3 = +0.46σ`, `hub` beats `linear` by `3.31×` contrast (`3.21×` SNR), and measured asymmetric readout relaxation is $P(0|1) = 1.83\%$ vs. $P(1|0) = 1.09\%$.
- **Continuum & Falsification Ledger (`schwinger/`, `falsifications/`):** Full $a \to 0$ continuum MPS + multi-cycle adiabatic sweep, exact $1/L$ finite-volume chiral gap scaling ($N_f=2$ $SU(2)_1$ WZW vs. gapped $N_f=1$ Schwinger mass $\mu_1 = g/\sqrt{\pi}$), and transparent Lakatosian falsification ledger (`W0-1`, `W1A`, `W2B`, `W2C`, `P2-1A/B/C`, `P2-2B`, `P3-1C`).
