# Phase 3 Track 2 — Lean 4.36 Audit (`W1B_ZGradedDilation_v2.lean`)

**Provenance (Hard Rule #0):** Setspace schematic originated by `@WhatMatMeans` (`inspired_by: "@WhatMatMeans"` preserved in header).

## Verification Summary

- **Target file:** `/home/jrob1/.gemini/antigravity/brain/3ebff8d9-c387-4a5c-80d6-a2156f9486e9/scratch/W1B_ZGradedDilation_v2.lean`
- **Command:** `cd /home/jrob1/projects/micro-frontier-lab/lean/strong_grh && time lake env lean /home/jrob1/.gemini/antigravity/brain/3ebff8d9-c387-4a5c-80d6-a2156f9486e9/scratch/W1B_ZGradedDilation_v2.lean`
- **Exit code:** `0`
- **Compile time:** `42.906s` real (`45.016s` user, `4.176s` sys)
- **Errors:** `0`
- **`sorry` / `sorryAx` / custom axioms:** `0`

## Fixes Applied

1. **`g2_gaugeTwist_channel_covariant`** (lines ~1543–1560): Extracted an abstract matrix helper `hterm` over opaque `Z K : Matrix (ZMod L) (ZMod L) ℂ` so `whnf` never unfolds `gaugeOp` or `D.krausOp` during associativity rewrites.
2. **`cor1_pwBranchShift_mul` & `cor1_pwBranchShift_commutes_proj`** (lines ~1738–1800): Fixed `x₀` tuple projection reduction (`if_pos hx0` + `dsimp only [x₀]`) and `Prod.ext` in `cor1_pwBranchShift_mul`; aligned the third coordinate condition `((c - k : ℤ) : ZMod L)` and removed duplicate `if_pos`/`if_neg` rewrites in `cor1_pwBranchShift_commutes_proj`.
3. **`cor3_regimeB_2d_dfs`** (lines ~2545–3038): Added `ω * star ω = 1` in `hU_unit`, fixed `hm_int` cast rewriting in `hθk`, added `Matrix.cons_val_zero` and fixed `mul_assoc`/`p0` rewrites in `hK0_ψ₂`/`hK1_ψ₂`/`hK0_ψ₁`/`hK1_ψ₁`, removed redundant `; rfl` in `hUP`, fixed `exact h` in `hP_Kadj`, and extracted `private lemma dfs_unitary_subspace_channel` over abstract `Matrix α α ℂ` to prevent `whnf` timeouts on concrete `P_DFS`/`U_DFS`/`D.krausOp`.
4. **`petzRecovery_exact_on_unitary_subspace` & `uhlmann_fidelity_isometry_invariant`** (lines ~3145–3290): Scoped `← hρ` rewrites to LHS via `conv_lhs => rw [← hρ]`, corrected `rw [hP_UP_adj]` and `rw [hσ_Eσ_P, hP_UP_adj]` to eliminate the `whnf` heartbeat timeout, and switched `uhlmann_fidelity_isometry_invariant` to `rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]`.

## `#print axioms` Audit

- **Total `#print axioms` checks:** `57` (`15` Phase 2 theorems + `42` Phase 3 Track 2 theorems/lemmas in the `#print axioms` section)
- **Axiom dependencies observed in `/tmp/w1b_v2_compile5.log`:**
  - `52` depend on `[propext, Classical.choice, Quot.sound]`
  - `2` depend on `[propext, Quot.sound]`
  - `3` depend on `[propext]`
- **Non-standard / `sorryAx` dependencies:** `0` (`bad_axioms=[]`)
