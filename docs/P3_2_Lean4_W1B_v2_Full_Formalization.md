---
title: "P3-2: Lean 4.36 Full W1B Formalization (G2, PW, Crooks, 2D DFS & Mixed-State Petz)"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/lean4
  - topic/quantum-information
---

# P3-2: Lean 4.36 Full `W1B` Formalization (`57/57` Theorems, Zero `sorry`)

> **Provenance (Hard Rule #0):** Originating from the *"Setspace extension of the Standard Model"* schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]]. Extends [[P2_3A_Lean4_W1B_Formal_Kernel_Proof]], [[W1B_Z_Graded_Isometric_Dilation_Parent_Def]], and [[W3_Gate5_Saturation_and_Outward_Handoff]].

## Kernel Verification Summary
- **File:** `W1B_ZGradedDilation_v2.lean` (copied into the standalone Track 4 outward bundle).
- **Lean / Build:** Lean `4.36.0` (`cd /home/jrob1/projects/micro-frontier-lab/lean/strong_grh && lake env lean W1B_ZGradedDilation_v2.lean`).
- **Result:** Exit code **`0`**, **`0` errors**, **`0` `sorry`/`sorryAx`**, **`42.906s`** wall time (`45.016s` user).
- **Theorem Count:** **57 / 57** machine-checked theorems (`15` Phase 2 baseline + `42` Phase 3 Track 2).
- **Axiom Hygiene (`#print axioms` on all 57 theorems):** `52` depend on `[propext, Classical.choice, Quot.sound]`, `2` on `[propext, Quot.sound]`, `3` on `[propext]`; **zero** custom axioms or `sorryAx`.

## Formalized Phase 3 Sections (Sections 5–9)
1. **Section 5 — `(G2)` Affine-Monotone Ancilla & Gauge-Covariant Grading:** `deltaD` additivity closure, `omegaVol` multiplicative closure, Regime A Setspace weights, Weyl–Heisenberg `gaugeOp` unitarity and shift intertwining (`g2_gauge_intertwining_shift`, `g2_intertwining_comp`), interior position commutator, `gaugeTwist` covariance/isometry/Gram-purity invariance, and `g2_channel_shift_equivariant`.
2. **Section 6 — Corollary 1 (Page–Wootters Clock Invariant):** Exact step invariance and path conservation of `pwCharge`, Setspace specialization (`cor1_pwSetspace_specialization`), finite-ring `PWState` charge projectors and branch shifts, `cor1_pwChannel_cptp`, and `cor1_pwChannel_preserves_charge_proj`.
3. **Section 7 — Corollary 2 (Boundary Crooks & Petz-Dual Reciprocity):** `glauberSym` ratio, `cor2_crooks_step_log_ratio`, `cor2_boundary_crooks_telescoping`, `cor2_setspace_boundary_crooks`, `cor2_integral_fluctuation_theorem`, `cor2_petz_dual_transition_reciprocity`, and `cor2_petz_detailed_balance_log_ratio`.
4. **Section 8 — Corollary 3 Regime B (2D Decoherence-Free Subspace):** `regimeBDilation_isometry`, Bloch-vector orthonormality and shift-eigenstate lemmas, exact lattice quantization iff (`cor3_dfs_lattice_quantization_iff`, `cor3_dfs_phi_zero_four_dvd_iff`), and `cor3_regimeB_2d_dfs`.
5. **Section 9 — Mixed-State Petz Recovery Fidelity:** `IsDensityMatrix`, `krausChannel`, `krausDual`, `petzRecovery`, PSD & trace preservation, maximally mixed unital reduction, `petzRecovery_exact_on_unitary_subspace`, `uhlmann_fidelity_isometry_invariant`, `uhlmann_fidelity_eq_one_of_exact_recovery`, and `cor3_regimeB_mixed_dfs_petz_fidelity_one`.
