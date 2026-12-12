---
title: "P2-3A: Lean 4.36 Zero-Sorry Formalization of Narrowed W1B (Z-Graded Isometric Dilation)"
date: 2026-12-11
type: synthesis
status: audited
inspired_by: "@WhatMatMeans"
tags:
  - kind/synthesis
  - status/audited
  - topic/setspace
  - topic/lean4
  - topic/quantum-channels
---

# P2-3A: Lean 4.36 Zero-`sorry` Formalization of Narrowed W1B

> **Provenance (Hard Rule #0):** Originating from the *"Setspace extension of the Standard Model"* schematic by **`@WhatMatMeans`** ($n = 2N_{\mathrm{CS}}$, $x_\mu = (n_\mu, d_\mu)$, $\mu = n_\mu + d_\mu - 1$, $2^d$ register). Hub: [[Setspace_WhatMatMeans_Hub]]. Machine-checks the narrowed core of [[W1B_Z_Graded_Isometric_Dilation_Parent_Def]].

## Verification Verdict: `VERIFIED` (Lean 4.36 Kernel)
- **File:** `W1B_ZGradedDilation.lean` (compiled against `/home/jrob1/projects/micro-frontier-lab/lean/strong_grh`, `leanprover/lean4:v4.36.0`).
- **Build Command:** `cd /home/jrob1/projects/micro-frontier-lab/lean/strong_grh && lake env lean W1B_ZGradedDilation.lean`
- **Result:** Exit code **`0`**, **`6.654s`**, **0 errors, 0 `sorry`, 0 `axiom`, 0 `native_decide`**.
- **Axiom Audit (`#print axioms`):** All **15 theorems** depend strictly on standard Lean axioms **`[propext, Classical.choice, Quot.sound]`** only (zero `sorryAx`, zero `Lean.ofReduceBool`).

---

## Machine-Checked Theorem Inventory (15 Theorems)

1. `Setspace.W1B.ZGradedDilation.theorem1_orthogonal_sector_vanishing` — Tensor cross-block $(K_j \otimes |\psi_j\rangle)^\dagger (K_k \otimes |\psi_k\rangle) = 0$ whenever $\langle\psi_j, \psi_k\rangle = 0$.
2. `Setspace.W1B.ZGradedDilation.theorem1_stinespring_isometry_iff_general` — Exact Stinespring isometry characterization for $L \ge 5$ without assuming $p_0 > 0$.
3. `Setspace.W1B.ZGradedDilation.theorem1_stinespring_isometry_iff` — For $L \ge 5, p_0, p_+, p_- > 0$: $V^\dagger V = I \iff M_{-+} = 0 \land \sqrt{p_+} M_{+0}^* + \sqrt{p_-} M_{-0} = 0$.
4. `Setspace.W1B.ZGradedDilation.theorem2_branch_vectors_linearIndependent` — Linear independence of $\sqrt{p_+}\,\varphi_+$ and $\sqrt{p_-}\,\varphi_-$.
5. `Setspace.W1B.ZGradedDilation.theorem2_gram_rank_ge_two` — Stinespring/Kraus Gram matrix satisfies $\mathrm{rank}(G) \ge 2$.
6. `Setspace.W1B.ZGradedDilation.theorem2_no_single_unitary_kraus` — No single-Kraus unitary channel $\rho \mapsto U\rho U^\dagger$ equals `D.channel` for $L \ge 5$.
7. `Setspace.W1B.ZGradedDilation.theorem3_algebraic_fidelity_lower_bound` — Exact algebraic identity $1 - (p_0^2 + p_+^2 + p_-^2) = 2(p_0 p_+ + p_0 p_- + p_+ p_-)$ and strict lower bound $1 - F^2 \ge 2 p_+ p_- > 0$.
8. `Setspace.W1B.ZGradedDilation.theorem3_petz_fidelity_formula` — Pure site-state Petz recovery fidelity $F^2 = \langle 0 | \mathcal{E}^\dagger(\mathcal{E}(|0\rangle\langle 0|)) | 0 \rangle = \mathrm{Tr}(\mathcal{E}(|0\rangle\langle 0|)^2) = \mathrm{Tr}(G^2)$.
9. `Setspace.W1B.ZGradedDilation.theorem3_petz_irreversibility` — Under Stinespring isometry + Bessel inequality: $F^2 = \mathrm{Tr}(G^2) \le p_0^2 + p_+^2 + p_-^2 + \frac{4 p_0 p_+ p_-}{p_+ + p_-} \le 1 - 2 p_+ p_- < 1$.
10. `Setspace.W1B.theorem4_coherent_generator_trace_zero` — $\mathrm{Tr}(-i[H, \rho]) = 0$.
11. `Setspace.W1B.theorem4_coherent_generator_conjTranspose` — $(-i[H, \rho])^\dagger = -i[H, \rho^\dagger]$ for Hermitian $H$.
12. `Setspace.W1B.theorem4_coherent_generator_preserves_hermitian` — Coherent commutator preserves Hermiticity.
13. `Setspace.W1B.ZGradedDilation.theorem4_effectiveHam_hermitian` — Effective Lamb-shift Hamiltonian satisfies $H_{\mathrm{eff}}^\dagger = H_{\mathrm{eff}}$.
14. `Setspace.W1B.ZGradedDilation.theorem4_w1b_channel_decomposition` — Exact channel decomposition $\mathcal{E}(\rho) = \mathcal{E}_{\mathrm{diag}}(\rho) - i[H_{\mathrm{eff}}, \rho]$.
15. `Setspace.W1B.ZGradedDilation.theorem4_unconditional_unitality` — Unconditional unitality $\mathcal{E}(I) = I$.

---

## Gate 3 Blind-Critic Scope Boundary
- **Formalized in Lean 4.36:** Narrowed W1B Theorems 1–4 (Stinespring isometry iff, $M_{-+}=0$, $\mathrm{rank}(G) \ge 2$, no single-unitary Kraus, pure-site-state Petz fidelity $F^2 = \mathrm{Tr}(G^2) \le 1 - 2 p_+ p_- < 1$, Hermitian Lamb-shift commutator, and unconditional unitality). Note that `theorem3_petz_fidelity_formula` uses the pure site state $|0\rangle\langle 0|$ and unital dual $\mathcal{E}^\dagger$ (valid because $\mathcal{E}(I) = I$ by Theorem 4e), rather than general mixed-state Uhlmann fidelity.
- **Not Formalized in Lean 4 (Remain in Markdown + SymPy Companion `wave1b_parent_definition_sympy.py`):** Axiom **(G2)** ($\Delta d(k) = c - k, \Omega_k = b^{c-k}$), **Corollary 1** (Page–Wootters conserved charge), **Corollary 2** (Boundary Crooks), **Corollary 3 Regime B** (2D DFS on $\mathbb{Z}_{4m}$), and **Corollary 4** ($P$-breaking iff).
