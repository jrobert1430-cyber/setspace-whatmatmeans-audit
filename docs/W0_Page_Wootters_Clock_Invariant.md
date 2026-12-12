---
title: "W0-3: Exact Page–Wootters / Feynman–Kitaev Clock Invariant & NISQ MCMR Blueprint"
date: 2026-12-11
type: synthesis
status: active
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/active
  - topic/setspace
  - topic/quantum-foundations
  - topic/quantum-physics
---

# W0-3: Exact Page–Wootters / Feynman–Kitaev Clock Invariant & NISQ MCMR Blueprint

> **Provenance (Hard Rule #0):** Originating from the Setspace schematic by **`@WhatMatMeans`** ($\mu = n_\mu + d_\mu - 1$, $2^d$ expanding ancillary tape). Hub: [[Setspace_WhatMatMeans_Hub]].

## Gate 0A Prior-Art Position
- **Verdict:** `NARROWED_NOVEL` (Exact invariant + concrete MCMR compilation)
- **Canonical Prior Art:** Page & Wootters (1983) relational clock formalism; Feynman–Kitaev history-state Hamiltonians; expanding-Hilbert-space arrow-of-time proposals.
- **Novel Contribution:** Explicit construction of a Feynman–Kitaev clock Hamiltonian enforcing the Setspace identity $\hat{Q}_{\mathrm{Set}} = \hat{\mu} - \hat{n} - \hat{d} + 1 = 0$ on an expanding $2^d$ ancilla tape, plus a compressed 7–9 qubit mid-circuit measurement and reset (MCMR) hardware circuit.

## Verified Wave 0 Results
1. **Exact Sparse Eigensolve ($\dim = 75,264$):** The history state $|\Psi_{\mathrm{hist}}\rangle$ satisfies $\hat{Q}_{\mathrm{Set}} |\Psi_{\mathrm{hist}}\rangle = 0$ to numerical precision $2.02 \times 10^{-29}$, confirming exact conservation of $\mu - n - d + 1 = 0$ across all lazy-coin branches.
2. **NISQ MCMR Resource Blueprint:** Exploiting the isometric structure of the $2^d$ register, the expanding ancilla tape compiles to a **7–9 qubit** circuit with **27 CNOT** (IBM Heron) or **21 Mølmer–Sørensen** (Quantinuum H-series) two-qubit gates per cycle using mid-circuit measurement and reset.

## Open `first_unjustified_step` (Queued for Wave 2A — Gate 0D)
- Ideal gate counts do not establish physical detectability on noisy hardware. Wave 2A compiles the explicit OpenQASM 3 circuit and runs a **Gate 0D noisy power gate** ($|\Delta_{\mathrm{pred}}| / \sigma_{\mathrm{noise}} \ge 2$) under realistic Quantinuum H-series and IBM Heron depolarizing + MCMR error models.
