/-
Copyright (c) 2026 Micro-Frontier Lab.
inspired_by: "@WhatMatMeans"

W1B v2: Z-Graded Isometric Quantum Markov Dilation — Extended Lean 4.36 Zero-`sorry` Formalization
===================================================================================================

Provenance (Hard Rule #0):
  Setspace schematic originated by `@WhatMatMeans`
  (n = 2 N_CS, x_mu = (n_mu, d_mu), mu = n_mu + d_mu - 1, 2^d register).
  Preserves all 15 Phase 2 theorems of W1B over `ZMod L` (L >= 5) and extends with:
  - Section 5 (G2): Affine-monotone ancilla functional, Weyl-Heisenberg gauge-covariant
    grading intertwining, composition closure, interior [n_hat, S_k] = k S_k, and gauge/shift invariance
  - Section 6 (Corollary 1): Page-Wootters conserved charge Q_hat = c*mu - n - d + d_0
    and finite-ring projector invariance under the W1B Page-Wootters propagator
  - Section 7 (Corollary 2): Topological Boundary Crooks fluctuation relation, Glauber
    detailed-balance log-ratio, integral fluctuation theorem, and Petz-dual transition reciprocity
  - Section 8 (Corollary 3 Regime B): Exact 2D Decoherence-Free Subspace (DFS) and
    lattice quantization iff (2 | L /\ phi in pi/2 + (2*pi/L) Z)
  - Section 9: Mixed-state Petz recovery channel on density matrices, exact DFS recovery (F = 1),
    and Uhlmann fidelity invariance under isometric dilation
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option linter.unusedSectionVars false

noncomputable section

open scoped Matrix
open Matrix BigOperators

namespace Setspace.W1B

/-! ### 1. Branch Alphabet and Z/LZ Shift Algebra -/

/-- The three shift branches `k ∈ {+1, 0, -1}`. -/
inductive Branch : Type
  | plus
  | zero
  | minus
  deriving DecidableEq, Repr

instance : Fintype Branch where
  elems := {.plus, .zero, .minus}
  complete := fun b => by cases b <;> simp

namespace Branch

/-- Integer shift associated with each branch. -/
def toInt : Branch → ℤ
  | .plus  => 1
  | .zero  => 0
  | .minus => -1

@[simp] lemma toInt_plus : Branch.plus.toInt = 1 := rfl
@[simp] lemma toInt_zero : Branch.zero.toInt = 0 := rfl
@[simp] lemma toInt_minus : Branch.minus.toInt = -1 := rfl

lemma sum_univ {M : Type*} [AddCommMonoid M] (f : Branch → M) :
    (∑ b : Branch, f b) = f .plus + f .zero + f .minus := by
  have h : (Finset.univ : Finset Branch) = {.plus, .zero, .minus} := rfl
  rw [h, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simp
  · simp

lemma sum_univ_real (f : Branch → ℝ) :
    (∑ b : Branch, f b) = f .plus + f .zero + f .minus := by
  have h : (Finset.univ : Finset Branch) = {.plus, .zero, .minus} := rfl
  rw [h, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · ring
  · simp
  · simp

end Branch

section ShiftAlgebra

variable (L : ℕ) [NeZero L]

/-- Unitary shift matrix `S_k = T^k` on `ℂ^L` indexed by `ZMod L`:
    `(shiftMat L k) r c = 1` iff `r = c + k`. -/
def shiftMat (k : ℤ) : Matrix (ZMod L) (ZMod L) ℂ :=
  fun r c => if r = c + (k : ZMod L) then 1 else 0

lemma shiftMat_zero : shiftMat L 0 = (1 : Matrix (ZMod L) (ZMod L) ℂ) := by
  ext r c
  simp [shiftMat, Matrix.one_apply]

lemma shiftMat_conjTranspose (k : ℤ) :
    (shiftMat L k)ᴴ = shiftMat L (-k) := by
  ext r c
  simp only [Matrix.conjTranspose_apply, shiftMat]
  split_ifs with h1 h2 h2
  · simp
  · exfalso; apply h2
    have h1' : c = r + (k : ZMod L) := h1
    rw [h1']; push_cast; ring
  · exfalso; apply h1
    have h2' : r = c + ((-k : ℤ) : ZMod L) := h2
    rw [h2']; push_cast; ring
  · simp

lemma shiftMat_mul (j k : ℤ) :
    shiftMat L j * shiftMat L k = shiftMat L (j + k) := by
  ext r c
  simp only [Matrix.mul_apply, shiftMat]
  rw [Finset.sum_eq_single (c + (k : ZMod L))]
  · simp only [↓reduceIte, mul_one, Int.cast_add]
    by_cases hr : r = c + (k : ZMod L) + (j : ZMod L)
    · have hr' : r = c + ((j : ZMod L) + (k : ZMod L)) := by rw [hr]; ring
      simp only [hr, ↓reduceIte]
      simp [show c + (k : ZMod L) + (j : ZMod L) = c + ((j : ZMod L) + (k : ZMod L)) by ring]
    · have hr' : r ≠ c + ((j : ZMod L) + (k : ZMod L)) := by
        intro h; apply hr; rw [h]; ring
      simp [hr, hr']
  · intro x _ hx
    simp [hx]
  · intro h
    exact absurd (Finset.mem_univ _) h

lemma shiftMat_conjTranspose_mul (j k : ℤ) :
    (shiftMat L j)ᴴ * shiftMat L k = shiftMat L (k - j) := by
  rw [shiftMat_conjTranspose, shiftMat_mul]
  congr 1
  ring

lemma shiftMat_mul_conjTranspose (j k : ℤ) :
    shiftMat L j * (shiftMat L k)ᴴ = shiftMat L (j - k) := by
  rw [shiftMat_conjTranspose, shiftMat_mul]
  rfl

lemma shiftMat_unitary_left (k : ℤ) :
    (shiftMat L k)ᴴ * shiftMat L k = 1 := by
  rw [shiftMat_conjTranspose_mul, sub_self, shiftMat_zero]

lemma shiftMat_unitary_right (k : ℤ) :
    shiftMat L k * (shiftMat L k)ᴴ = 1 := by
  rw [shiftMat_mul_conjTranspose, sub_self, shiftMat_zero]

/-- For `L ≥ 5`, small integer shifts `a, b ∈ {-2, -1, 0, 1, 2}` induce distinct
    elements in `ZMod L` whenever `a ≠ b`. -/
lemma zmod_cast_eq_iff_of_five_le {L : ℕ} (hL : 5 ≤ L) {a b : ℤ}
    (ha : -2 ≤ a ∧ a ≤ 2) (hb : -2 ≤ b ∧ b ≤ 2) :
    (a : ZMod L) = (b : ZMod L) ↔ a = b := by
  constructor
  · intro hab
    have hdvd : (L : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp hab
    have hlo : -(L : ℤ) < b - a := by linarith
    have hhi : b - a < (L : ℤ) := by linarith
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    linarith
  · intro h; rw [h]

lemma shiftMat_eval_zero_col {L : ℕ} [NeZero L] (hL : 5 ≤ L) {a d : ℤ}
    (ha : -2 ≤ a ∧ a ≤ 2) (hd : -2 ≤ d ∧ d ≤ 2) :
    shiftMat L d (a : ZMod L) (0 : ZMod L) = if a = d then 1 else 0 := by
  simp only [shiftMat, zero_add]
  by_cases had : a = d
  · subst had; simp
  · have hne : (a : ZMod L) ≠ (d : ZMod L) := by
      intro h
      exact had ((zmod_cast_eq_iff_of_five_le hL ha hd).mp h)
    simp [had, hne]

lemma zmod_one_ne_zero_of_five_le {L : ℕ} (hL : 5 ≤ L) : (1 : ZMod L) ≠ 0 := by
  intro h
  have h' : ((1 : ℤ) : ZMod L) = ((0 : ℤ) : ZMod L) := by simpa using h
  have := (zmod_cast_eq_iff_of_five_le hL ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mp h'
  omega

lemma zmod_two_ne_zero_of_five_le {L : ℕ} (hL : 5 ≤ L) : (2 : ZMod L) ≠ 0 := by
  intro h
  have h' : ((2 : ℤ) : ZMod L) = ((0 : ℤ) : ZMod L) := by simpa using h
  have := (zmod_cast_eq_iff_of_five_le hL ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩).mp h'
  omega

end ShiftAlgebra

/-! ### 2. Inner Products on Finite Ancilla Space `E → ℂ` -/

section AncillaInner

variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma finset_sum_complex_re {ι : Type*} (s : Finset ι) (f : ι → ℂ) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

/-- Standard complex inner product `⟪u, v⟫ = ∑ e, star (u e) * v e` (conjugate-linear in `u`). -/
def innerC (u v : E → ℂ) : ℂ := ∑ e : E, star (u e) * v e

lemma innerC_conj_symm (u v : E → ℂ) : star (innerC u v) = innerC v u := by
  simp [innerC, star_sum, mul_comm]

lemma innerC_add_right (u v w : E → ℂ) :
    innerC u (v + w) = innerC u v + innerC u w := by
  simp [innerC, mul_add, Finset.sum_add_distrib]

lemma innerC_smul_right (c : ℂ) (u v : E → ℂ) :
    innerC u (c • v) = c * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

lemma innerC_smul_left (c : ℂ) (u v : E → ℂ) :
    innerC (c • u) v = star c * innerC u v := by
  simp only [innerC, Pi.smul_apply, smul_eq_mul, star_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

lemma innerC_self_nonneg (u : E → ℂ) : 0 ≤ (innerC u u).re := by
  simp only [innerC, finset_sum_complex_re]
  refine Finset.sum_nonneg fun e _ => ?_
  have h : (star (u e) * u e).re = Complex.normSq (u e) := by
    simp [Complex.normSq_apply]
  rw [h]
  exact Complex.normSq_nonneg (u e)

lemma innerC_self_re (u : E → ℂ) :
    (innerC u u).re = ∑ e : E, Complex.normSq (u e) := by
  simp only [innerC, finset_sum_complex_re]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [Complex.normSq_apply]

/-- Bessel's inequality for two orthonormal vectors `φ₁, φ₂ : E → ℂ` and any `w : E → ℂ`:
    `normSq ⟪φ₁, w⟫ + normSq ⟪φ₂, w⟫ ≤ (innerC w w).re`. -/
lemma bessel_two_orthonormal (φ₁ φ₂ w : E → ℂ)
    (h1 : innerC φ₁ φ₁ = 1) (h2 : innerC φ₂ φ₂ = 1) (h12 : innerC φ₁ φ₂ = 0) :
    Complex.normSq (innerC φ₁ w) + Complex.normSq (innerC φ₂ w) ≤ (innerC w w).re := by
  let c₁ := innerC φ₁ w
  let c₂ := innerC φ₂ w
  let r : E → ℂ := w - c₁ • φ₁ - c₂ • φ₂
  have h21 : innerC φ₂ φ₁ = 0 := by
    rw [← innerC_conj_symm, h12, star_zero]
  have hsub : ∀ u v : E → ℂ, innerC u (v - c₁ • φ₁ - c₂ • φ₂) =
      innerC u v - c₁ * innerC u φ₁ - c₂ * innerC u φ₂ := by
    intro u v
    simp only [innerC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, Finset.mul_sum]
    have s1 : (∑ e : E, star (u e) * (c₁ * φ₁ e)) = ∑ e : E, c₁ * (star (u e) * φ₁ e) := by
      refine Finset.sum_congr rfl fun e _ => by ring
    have s2 : (∑ e : E, star (u e) * (c₂ * φ₂ e)) = ∑ e : E, c₂ * (star (u e) * φ₂ e) := by
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [s1, s2]
  have hr_left : ∀ v : E → ℂ, innerC (w - c₁ • φ₁ - c₂ • φ₂) v =
      innerC w v - star c₁ * innerC φ₁ v - star c₂ * innerC φ₂ v := by
    intro v
    simp only [innerC, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub, star_mul,
      sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have s1 : (∑ e : E, star (φ₁ e) * star c₁ * v e) =
        ∑ e : E, star c₁ * (star (φ₁ e) * v e) := by
      refine Finset.sum_congr rfl fun e _ => by ring
    have s2 : (∑ e : E, star (φ₂ e) * star c₂ * v e) =
        ∑ e : E, star c₂ * (star (φ₂ e) * v e) := by
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [s1, s2]
  have hr_eq : innerC r r = innerC w w - (star c₁ * c₁ + star c₂ * c₂) := by
    have hw1 : innerC w φ₁ = star c₁ := by rw [← innerC_conj_symm φ₁ w]
    have hw2 : innerC w φ₂ = star c₂ := by rw [← innerC_conj_symm φ₂ w]
    have hc1_eq : innerC φ₁ w = c₁ := rfl
    have hc2_eq : innerC φ₂ w = c₂ := rfl
    change innerC (w - c₁ • φ₁ - c₂ • φ₂) (w - c₁ • φ₁ - c₂ • φ₂) = _
    rw [hr_left (w - c₁ • φ₁ - c₂ • φ₂), hsub w w, hsub φ₁ w, hsub φ₂ w, h1, h2, h12, h21,
      hw1, hw2, hc1_eq, hc2_eq]
    ring
  have hr_nonneg : 0 ≤ (innerC r r).re := innerC_self_nonneg r
  rw [hr_eq] at hr_nonneg
  have hns1 : (star c₁ * c₁).re = Complex.normSq c₁ := by
    simp [Complex.normSq_apply]
  have hns2 : (star c₂ * c₂).re = Complex.normSq c₂ := by
    simp [Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.add_re] at hr_nonneg
  rw [hns1, hns2] at hr_nonneg
  linarith

end AncillaInner

/-! ### 3. Parent Object: Z-Graded Isometric Quantum Markov Dilation (W1B) -/

/-- Parent object `D` for a Z-graded quantum Markov dilation over `ZMod L` with ancilla `E`. -/
structure ZGradedDilation (L : ℕ) (E : Type*) [Fintype E] [DecidableEq E] where
  p : Branch → ℝ
  φ : Branch → (E → ℂ)
  hp_nonneg : ∀ k, 0 ≤ p k
  hp_pos_plus : 0 < p .plus
  hp_pos_minus : 0 < p .minus
  hp_sum : p .plus + p .zero + p .minus = 1
  hφ_norm : ∀ k, innerC (φ k) (φ k) = 1

namespace ZGradedDilation

variable {L : ℕ} {E : Type*} [NeZero L] [Fintype E] [DecidableEq E]

/-- Branch overlap matrix `M j k = ⟪φ j, φ k⟫`. -/
def overlap (D : ZGradedDilation L E) (j k : Branch) : ℂ :=
  innerC (D.φ j) (D.φ k)

lemma overlap_self (D : ZGradedDilation L E) (k : Branch) : D.overlap k k = 1 :=
  D.hφ_norm k

lemma overlap_conj_symm (D : ZGradedDilation L E) (j k : Branch) :
    star (D.overlap j k) = D.overlap k j :=
  innerC_conj_symm (D.φ j) (D.φ k)

/-- Kraus operator `K_e = ∑ k, √(p_k) φ_k(e) S_k`. -/
def krausOp (D : ZGradedDilation L E) (e : E) : Matrix (ZMod L) (ZMod L) ℂ :=
  ∑ k : Branch, ((Real.sqrt (D.p k) : ℂ) * D.φ k e) • shiftMat L k.toInt

/-- Stinespring dilation operator `V : ℂ^L → ℂ^L ⊗ ℂ^E`,
    indexed as a `(ZMod L × E) × (ZMod L)` matrix. -/
def stinespringV (D : ZGradedDilation L E) : Matrix (ZMod L × E) (ZMod L) ℂ :=
  fun re c => D.krausOp re.2 re.1 c

/-- Quantum channel `E(ρ) = ∑ e, K_e ρ K_eᴴ`. -/
def channel (D : ZGradedDilation L E) (ρ : Matrix (ZMod L) (ZMod L) ℂ) :
    Matrix (ZMod L) (ZMod L) ℂ :=
  ∑ e : E, D.krausOp e * ρ * (D.krausOp e)ᴴ

/-- Adjoint channel (unital Petz recovery channel `R_{I/L}`) `Eᴴ(σ) = ∑ e, K_eᴴ σ K_e`. -/
def dualChannel (D : ZGradedDilation L E) (σ : Matrix (ZMod L) (ZMod L) ℂ) :
    Matrix (ZMod L) (ZMod L) ℂ :=
  ∑ e : E, (D.krausOp e)ᴴ * σ * D.krausOp e

/-- Kraus Gram matrix `G = ∑ k, p_k |φ_k⟩⟨φ_k|` on `E`. -/
def gramMat (D : ZGradedDilation L E) : Matrix E E ℂ :=
  fun e₁ e₂ => ∑ k : Branch, (D.p k : ℂ) * D.φ k e₁ * star (D.φ k e₂)

/-! #### Expansion of `K_eᴴ * K_{e'}` and `Vᴴ * V` -/

private lemma krausOp_conjTranspose_mul (D : ZGradedDilation L E) (e e' : E) :
    (D.krausOp e)ᴴ * D.krausOp e' =
      ∑ j : Branch, ∑ k : Branch,
        ((Real.sqrt (D.p j) : ℂ) * (Real.sqrt (D.p k) : ℂ) * (star (D.φ j e) * D.φ k e')) •
          shiftMat L (k.toInt - j.toInt) := by
  simp only [krausOp, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, shiftMat_conjTranspose_mul, smul_smul]
  congr 1
  simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
  ring

lemma stinespringV_conjTranspose_mul (D : ZGradedDilation L E) :
    (D.stinespringV)ᴴ * D.stinespringV =
      ∑ j : Branch, ∑ k : Branch,
        ((Real.sqrt (D.p j) : ℂ) * (Real.sqrt (D.p k) : ℂ) * D.overlap j k) •
          shiftMat L (k.toInt - j.toInt) := by
  have h1 : (D.stinespringV)ᴴ * D.stinespringV = ∑ e : E, (D.krausOp e)ᴴ * D.krausOp e := by
    ext r c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, stinespringV,
      Matrix.sum_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  rw [h1]
  simp_rw [D.krausOp_conjTranspose_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [overlap, innerC, Finset.mul_sum]

/-! ### Theorem 1: Stinespring Isometry & Off-Diagonal Vanishing -/

/-- **Theorem 1a (Direct Tensor-Sector Orthogonality):**
    For any family of Kraus blocks `K : Branch → Matrix (ZMod L) (ZMod L) ℂ` and ancilla
    states `ψ : Branch → (E → ℂ)`, the cross-sector inner product block
    `(K_j ⊗ |ψ_j⟩)ᴴ (K_k ⊗ |ψ_k⟩)` vanishes identically whenever shift ancilla sectors
    are orthogonal (`⟪ψ_j, ψ_k⟫ = 0`, in particular `Δn = ±2` with `M_{-+} = 0`). -/
theorem theorem1_orthogonal_sector_vanishing
    (K : Branch → Matrix (ZMod L) (ZMod L) ℂ) (ψ : Branch → (E → ℂ))
    (j k : Branch) (h_orth : innerC (ψ j) (ψ k) = 0) :
    let Vj : Matrix (ZMod L × E) (ZMod L) ℂ := fun re c => K j re.1 c * ψ j re.2
    let Vk : Matrix (ZMod L × E) (ZMod L) ℂ := fun re c => K k re.1 c * ψ k re.2
    Vjᴴ * Vk = 0 := by
  intro Vj Vk
  ext r c
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.zero_apply,
    Fintype.sum_prod_type]
  have hfactor : (∑ x : ZMod L, ∑ e : E, star (K j x r * ψ j e) * (K k x c * ψ k e)) =
      (∑ x : ZMod L, star (K j x r) * K k x c) * innerC (ψ j) (ψ k) := by
    simp only [innerC]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [star_mul]
    ring
  rw [hfactor, h_orth, mul_zero]

private lemma stinespringV_expanded (D : ZGradedDilation L E) :
    let c2 : ℂ := (Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) *
        D.overlap .minus .plus
    let c1 : ℂ := (Real.sqrt (D.p .zero) : ℂ) *
        ((Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero) +
          (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero)
    (D.stinespringV)ᴴ * D.stinespringV =
      1 + c2 • shiftMat L 2 + (star c2) • shiftMat L (-2) +
          c1 • shiftMat L 1 + (star c1) • shiftMat L (-1) := by
  intro c2 c1
  have hVdV := D.stinespringV_conjTranspose_mul
  have h_sum_p : (D.p .plus : ℂ) + (D.p .zero : ℂ) + (D.p .minus : ℂ) = 1 := by
    exact_mod_cast D.hp_sum
  have h_sqrt_sq : ∀ k, (Real.sqrt (D.p k) : ℂ) * (Real.sqrt (D.p k) : ℂ) = (D.p k : ℂ) := by
    intro k
    exact_mod_cast Real.mul_self_sqrt (D.hp_nonneg k)
  rw [hVdV]
  simp only [Branch.sum_univ, Branch.toInt_plus, Branch.toInt_zero, Branch.toInt_minus]
  have hdiag : ((Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * D.overlap .plus .plus) •
        shiftMat L (1 - 1) +
      ((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .zero .zero) •
        shiftMat L (0 - 0) +
      ((Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .minus) •
        shiftMat L (-1 - -1) = 1 := by
    simp only [sub_self, shiftMat_zero, D.overlap_self, mul_one, h_sqrt_sq, ← add_smul,
      h_sum_p, one_smul]
  have hm1p : D.overlap .plus .minus = star (D.overlap .minus .plus) := by
    rw [D.overlap_conj_symm]
  have h0p : D.overlap .zero .plus = star (D.overlap .plus .zero) := by
    rw [D.overlap_conj_symm]
  have h0m : D.overlap .zero .minus = star (D.overlap .minus .zero) := by
    rw [D.overlap_conj_symm]
  have hc2_star : star c2 = (Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) *
      D.overlap .plus .minus := by
    simp only [c2, star_mul, Complex.star_def, Complex.conj_ofReal, hm1p]
    ring
  have hc1_star : star c1 = (Real.sqrt (D.p .zero) : ℂ) *
      ((Real.sqrt (D.p .plus) : ℂ) * D.overlap .plus .zero +
        (Real.sqrt (D.p .minus) : ℂ) * star (D.overlap .minus .zero)) := by
    simp only [c1, star_mul, star_add, star_star]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  have hnorm : (1 : ℤ) - 0 = 1 ∧ (0 : ℤ) - (-1) = 1 ∧ (0 : ℤ) - 1 = -1 ∧ (-1 : ℤ) - 0 = -1 ∧
      (1 : ℤ) - (-1) = 2 ∧ (-1 : ℤ) - 1 = -2 := by norm_num
  rw [hnorm.1, hnorm.2.1, hnorm.2.2.1, hnorm.2.2.2.1, hnorm.2.2.2.2.1, hnorm.2.2.2.2.2]
  have h_rearrange :
      ((((Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * D.overlap .plus .plus) •
          shiftMat L (1 - 1) +
        ((Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .plus .zero) •
          shiftMat L (-1) +
        ((Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * D.overlap .plus .minus) •
          shiftMat L (-2)) +
      (((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * D.overlap .zero .plus) •
          shiftMat L 1 +
        ((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .zero .zero) •
          shiftMat L (0 - 0) +
        ((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * D.overlap .zero .minus) •
          shiftMat L (-1)) +
      (((Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * D.overlap .minus .plus) •
          shiftMat L 2 +
        ((Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .minus .zero) •
          shiftMat L 1 +
        ((Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .minus) •
          shiftMat L (-1 - -1))) =
      (((Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * D.overlap .plus .plus) •
          shiftMat L (1 - 1) +
        ((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .zero .zero) •
          shiftMat L (0 - 0) +
        ((Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .minus) •
          shiftMat L (-1 - -1)) +
      c2 • shiftMat L 2 + (star c2) • shiftMat L (-2) +
      c1 • shiftMat L 1 + (star c1) • shiftMat L (-1) := by
    rw [hc2_star, hc1_star]
    simp only [c2, c1, h0p, h0m]
    ext r c
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h_rearrange, hdiag]

/-- **Theorem 1b (General W1B Stinespring Isometry Characterization for `L ≥ 5`):**
    Holds for all `p .zero ≥ 0` and `p .plus, p .minus > 0`. -/
theorem theorem1_stinespring_isometry_iff_general (D : ZGradedDilation L E) (hL : 5 ≤ L) :
    (D.stinespringV)ᴴ * D.stinespringV = 1 ↔
      D.overlap .minus .plus = 0 ∧
      (Real.sqrt (D.p .zero) : ℂ) *
        ((Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero) +
          (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero) = 0 := by
  let c2 : ℂ := (Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) *
      D.overlap .minus .plus
  let c1 : ℂ := (Real.sqrt (D.p .zero) : ℂ) *
      ((Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero) +
        (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero)
  have hexp : (D.stinespringV)ᴴ * D.stinespringV =
      1 + c2 • shiftMat L 2 + (star c2) • shiftMat L (-2) +
          c1 • shiftMat L 1 + (star c1) • shiftMat L (-1) := D.stinespringV_expanded
  have hsqrt_plus : (Real.sqrt (D.p .plus) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr D.hp_pos_plus).ne'
  have hsqrt_minus : (Real.sqrt (D.p .minus) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr D.hp_pos_minus).ne'
  constructor
  · intro hiso
    have h2 : ((D.stinespringV)ᴴ * D.stinespringV) (2 : ZMod L) (0 : ZMod L) =
        (1 : Matrix (ZMod L) (ZMod L) ℂ) (2 : ZMod L) (0 : ZMod L) := by rw [hiso]
    have h1 : ((D.stinespringV)ᴴ * D.stinespringV) (1 : ZMod L) (0 : ZMod L) =
        (1 : Matrix (ZMod L) (ZMod L) ℂ) (1 : ZMod L) (0 : ZMod L) := by rw [hiso]
    rw [hexp] at h2 h1
    have h1_20 : (1 : Matrix (ZMod L) (ZMod L) ℂ) (2 : ZMod L) (0 : ZMod L) = 0 := by
      simp [zmod_two_ne_zero_of_five_le hL]
    have h1_10 : (1 : Matrix (ZMod L) (ZMod L) ℂ) (1 : ZMod L) (0 : ZMod L) = 0 := by
      simp [zmod_one_ne_zero_of_five_le hL]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h2 h1
    have e22 : shiftMat L 2 (2 : ZMod L) (0 : ZMod L) = 1 := by
      simpa using shiftMat_eval_zero_col hL (a := 2) (d := 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have e2m2 : shiftMat L (-2) (2 : ZMod L) (0 : ZMod L) = 0 := by
      simpa using shiftMat_eval_zero_col hL (a := 2) (d := -2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have e21 : shiftMat L 1 (2 : ZMod L) (0 : ZMod L) = 0 := by
      simpa using shiftMat_eval_zero_col hL (a := 2) (d := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have e2m1 : shiftMat L (-1) (2 : ZMod L) (0 : ZMod L) = 0 := by
      simpa using shiftMat_eval_zero_col hL (a := 2) (d := -1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have e12 : shiftMat L 2 (1 : ZMod L) (0 : ZMod L) = 0 := by
      simpa using shiftMat_eval_zero_col hL (a := 1) (d := 2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have e1m2 : shiftMat L (-2) (1 : ZMod L) (0 : ZMod L) = 0 := by
      simpa using shiftMat_eval_zero_col hL (a := 1) (d := -2) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have e11 : shiftMat L 1 (1 : ZMod L) (0 : ZMod L) = 1 := by
      simpa using shiftMat_eval_zero_col hL (a := 1) (d := 1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    have e1m1 : shiftMat L (-1) (1 : ZMod L) (0 : ZMod L) = 0 := by
      simpa using shiftMat_eval_zero_col hL (a := 1) (d := -1) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    rw [h1_20, e22, e2m2, e21, e2m1] at h2
    rw [h1_10, e12, e1m2, e11, e1m1] at h1
    have hc2 : c2 = 0 := by simpa using h2
    have hc1 : c1 = 0 := by simpa using h1
    have hm : D.overlap .minus .plus = 0 := by
      have hprod : (Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) ≠ 0 :=
        mul_ne_zero hsqrt_minus hsqrt_plus
      exact (mul_eq_zero.mp hc2).resolve_left hprod
    exact ⟨hm, hc1⟩
  · rintro ⟨hm, hc1⟩
    have hc2 : c2 = 0 := by simp [c2, hm]
    have hc1' : c1 = 0 := hc1
    rw [hexp, hc2, hc1']
    simp

/-- **Theorem 1c (W1B Stinespring Isometry Characterization with `p_0 > 0`, `L ≥ 5`):**
    `Vᴴ V = I_S` iff `M_{-+} = 0` and `√(p_+) star(M_{+0}) + √(p_-) M_{-0} = 0`. -/
theorem theorem1_stinespring_isometry_iff (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (hp0 : 0 < D.p .zero) :
    (D.stinespringV)ᴴ * D.stinespringV = 1 ↔
      D.overlap .minus .plus = 0 ∧
      (Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero) +
        (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero = 0 := by
  rw [D.theorem1_stinespring_isometry_iff_general hL]
  have hsqrt0 : (Real.sqrt (D.p .zero) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hp0).ne'
  simp [hsqrt0]

/-! ### Theorem 2: Minimal Kraus/Gram Rank ≥ 2 & Single-Unitary Impossibility -/

/-- **Theorem 2a (Linear Independence of Orthogonal Positive-Weight Branch Vectors):**
    Whenever `p_+ > 0`, `p_- > 0`, and `M_{-+} = ⟪φ_-, φ_+⟫ = 0`, the two weighted branch
    vectors `v_+ = √(p_+) • φ_+` and `v_- = √(p_-) • φ_-` are linearly independent over `ℂ`. -/
theorem theorem2_branch_vectors_linearIndependent (D : ZGradedDilation L E)
    (h_orth : D.overlap .minus .plus = 0) :
    let v : Fin 2 → (E → ℂ) :=
      ![(Real.sqrt (D.p .plus) : ℂ) • D.φ .plus,
        (Real.sqrt (D.p .minus) : ℂ) • D.φ .minus]
    LinearIndependent ℂ v := by
  intro v
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hsum : c 0 • v 0 + c 1 • v 1 = 0 := by
    simpa [Fin.sum_univ_two] using hc
  have h12 : innerC (D.φ .plus) (D.φ .minus) = 0 := by
    rw [← innerC_conj_symm]
    change star (D.overlap .minus .plus) = 0
    rw [h_orth, star_zero]
  have h21 : innerC (D.φ .minus) (D.φ .plus) = 0 := h_orth
  have h_plus_norm : innerC (D.φ .plus) (D.φ .plus) = 1 := D.hφ_norm .plus
  have h_minus_norm : innerC (D.φ .minus) (D.φ .minus) = 1 := D.hφ_norm .minus
  have hsqrt_plus : (Real.sqrt (D.p .plus) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr D.hp_pos_plus).ne'
  have hsqrt_minus : (Real.sqrt (D.p .minus) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr D.hp_pos_minus).ne'
  have hc0 : c 0 = 0 := by
    have h0 : innerC (D.φ .plus) (c 0 • v 0 + c 1 • v 1) = 0 := by
      rw [hsum]; simp [innerC]
    rw [innerC_add_right, innerC_smul_right, innerC_smul_right] at h0
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one,
      innerC_smul_right, h_plus_norm, h12, mul_one, mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_right hsqrt_plus
  have hc1 : c 1 = 0 := by
    have h1 : innerC (D.φ .minus) (c 0 • v 0 + c 1 • v 1) = 0 := by
      rw [hsum]; simp [innerC]
    rw [innerC_add_right, innerC_smul_right, innerC_smul_right] at h1
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one,
      innerC_smul_right, h21, h_minus_norm, mul_zero, zero_add, mul_one] at h1
    exact (mul_eq_zero.mp h1).resolve_right hsqrt_minus
  intro i
  fin_cases i <;> assumption

private lemma innerC_gramMat_mulVec (D : ZGradedDilation L E) (w : E → ℂ) :
    (innerC w (D.gramMat.mulVec w)).re =
      ∑ k : Branch, D.p k * Complex.normSq (innerC (D.φ k) w) := by
  have hmv : ∀ e₁ : E, D.gramMat.mulVec w e₁ =
      ∑ k : Branch, ((D.p k : ℂ) * innerC (D.φ k) w) * D.φ k e₁ := by
    intro e₁
    simp only [Matrix.mulVec, dotProduct, gramMat, innerC, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e₂ _ => ?_
    ring
  have hinner : innerC w (D.gramMat.mulVec w) =
      ∑ k : Branch, (D.p k : ℂ) * (star (innerC (D.φ k) w) * innerC (D.φ k) w) := by
    simp only [innerC]
    simp_rw [hmv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsub : ∀ e₁ : E, star (w e₁) * ((D.p k : ℂ) * innerC (D.φ k) w * D.φ k e₁) =
        (D.p k : ℂ) * innerC (D.φ k) w * (star (w e₁) * D.φ k e₁) := by
      intro e₁; ring
    simp_rw [hsub, ← Finset.mul_sum]
    have hconj : (∑ e₁ : E, star (w e₁) * D.φ k e₁) = star (innerC (D.φ k) w) := by
      change innerC w (D.φ k) = star (innerC (D.φ k) w)
      rw [innerC_conj_symm]
    rw [hconj]
    dsimp only [innerC]
    ring
  rw [hinner, finset_sum_complex_re]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hns : (star (innerC (D.φ k) w) * innerC (D.φ k) w).re = Complex.normSq (innerC (D.φ k) w) := by
    simp [Complex.normSq_apply]
  have him : (star (innerC (D.φ k) w) * innerC (D.φ k) w).im = 0 := by
    simp [Complex.mul_im]; ring
  rw [Complex.mul_re, hns, him]
  simp

/-- **Theorem 2b (Minimal Kraus Gram Matrix Rank ≥ 2):**
    When `p_+ > 0`, `p_- > 0`, and `M_{-+} = ⟪φ_-, φ_+⟫ = 0`, the Kraus Gram matrix
    `G = ∑ k, p_k |φ_k⟩⟨φ_k|` maps `φ_+` and `φ_-` to two linearly independent columns
    in its range, hence `2 ≤ G.rank`. -/
theorem theorem2_gram_rank_ge_two (D : ZGradedDilation L E)
    (h_orth : D.overlap .minus .plus = 0) :
    2 ≤ D.gramMat.rank := by
  let u : Fin 2 → (E → ℂ) := ![D.gramMat.mulVec (D.φ .plus), D.gramMat.mulVec (D.φ .minus)]
  have h_li : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : D.gramMat.mulVec (c 0 • D.φ .plus + c 1 • D.φ .minus) = 0 := by
      have h0 : c 0 • u 0 + c 1 • u 1 = 0 := by simpa [Fin.sum_univ_two] using hc
      simpa [u, Matrix.mulVec_add, Matrix.mulVec_smul] using h0
    let w : E → ℂ := c 0 • D.φ .plus + c 1 • D.φ .minus
    have hre : (innerC w (D.gramMat.mulVec w)).re = 0 := by
      have hzero : innerC w (D.gramMat.mulVec w) = 0 := by
        change innerC w (D.gramMat.mulVec (c 0 • D.φ .plus + c 1 • D.φ .minus)) = 0
        rw [hsum]; simp [innerC]
      rw [hzero, Complex.zero_re]
    rw [D.innerC_gramMat_mulVec w] at hre
    have hall : ∀ k ∈ (Finset.univ : Finset Branch),
        D.p k * Complex.normSq (innerC (D.φ k) w) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun k _ =>
        mul_nonneg (D.hp_nonneg k) (Complex.normSq_nonneg _)).mp hre
    have h12 : innerC (D.φ .plus) (D.φ .minus) = 0 := by
      rw [← innerC_conj_symm]
      change star (D.overlap .minus .plus) = 0
      rw [h_orth, star_zero]
    have h21 : innerC (D.φ .minus) (D.φ .plus) = 0 := h_orth
    have hw_plus : innerC (D.φ .plus) w = c 0 := by
      calc innerC (D.φ .plus) (c 0 • D.φ .plus + c 1 • D.φ .minus)
          = c 0 * innerC (D.φ .plus) (D.φ .plus) + c 1 * innerC (D.φ .plus) (D.φ .minus) := by
            rw [innerC_add_right, innerC_smul_right, innerC_smul_right]
        _ = c 0 := by rw [D.hφ_norm .plus, h12]; ring
    have hw_minus : innerC (D.φ .minus) w = c 1 := by
      calc innerC (D.φ .minus) (c 0 • D.φ .plus + c 1 • D.φ .minus)
          = c 0 * innerC (D.φ .minus) (D.φ .plus) + c 1 * innerC (D.φ .minus) (D.φ .minus) := by
            rw [innerC_add_right, innerC_smul_right, innerC_smul_right]
        _ = c 1 := by rw [h21, D.hφ_norm .minus]; ring
    have hc0_ns : Complex.normSq (c 0) = 0 := by
      have hp := hall .plus (Finset.mem_univ _)
      rw [hw_plus] at hp
      exact (mul_eq_zero.mp hp).resolve_left D.hp_pos_plus.ne'
    have hc1_ns : Complex.normSq (c 1) = 0 := by
      have hm := hall .minus (Finset.mem_univ _)
      rw [hw_minus] at hm
      exact (mul_eq_zero.mp hm).resolve_left D.hp_pos_minus.ne'
    intro i
    fin_cases i
    · exact Complex.normSq_eq_zero.mp hc0_ns
    · exact Complex.normSq_eq_zero.mp hc1_ns
  have hrange : ∀ i : Fin 2, u i ∈ LinearMap.range D.gramMat.mulVecLin := by
    intro i
    fin_cases i
    · exact ⟨D.φ .plus, rfl⟩
    · exact ⟨D.φ .minus, rfl⟩
  have hle : Submodule.span ℂ (Set.range u) ≤ LinearMap.range D.gramMat.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hrange i
  have hrank_span : Module.finrank ℂ (Submodule.span ℂ (Set.range u)) = 2 := by
    rw [finrank_span_eq_card h_li, Fintype.card_fin]
  have hle_finrank := Submodule.finrank_mono hle
  rw [hrank_span] at hle_finrank
  exact hle_finrank

/-! ### Theorem 3: Exact Irreversibility & Fidelity-Drop Lower Bound -/

/-- **Theorem 3a (Exact Algebraic Fidelity-Drop Identity & Lower Bound):**
    For any branch weights `p_0 ≥ 0`, `p_+, p_- > 0` with `p_+ + p_0 + p_- = 1`,
    we have `1 - (p_0² + p_+² + p_-²) = 2(p_0 p_+ + p_0 p_- + p_+ p_-)` and
    whenever `F² ≤ p_0² + p_+² + p_-²`, the fidelity deficit satisfies
    `1 - F² ≥ 2 p_+ p_- > 0`. -/
theorem theorem3_algebraic_fidelity_lower_bound
    (p0 pp pm F2 : ℝ) (hp0 : 0 ≤ p0) (hpp : 0 < pp) (hpm : 0 < pm)
    (hsum : pp + p0 + pm = 1) (hF2 : F2 ≤ p0 ^ 2 + pp ^ 2 + pm ^ 2) :
    1 - (p0 ^ 2 + pp ^ 2 + pm ^ 2) = 2 * (p0 * pp + p0 * pm + pp * pm) ∧
      2 * pp * pm ≤ 1 - F2 ∧
      0 < 2 * pp * pm := by
  have hid : 1 - (p0 ^ 2 + pp ^ 2 + pm ^ 2) = 2 * (p0 * pp + p0 * pm + pp * pm) := by
    have h1 : (pp + p0 + pm) ^ 2 = 1 := by rw [hsum]; norm_num
    linarith
  have hcross1 : 0 ≤ p0 * pp := mul_nonneg hp0 hpp.le
  have hcross2 : 0 ≤ p0 * pm := mul_nonneg hp0 hpm.le
  have hbound : 2 * pp * pm ≤ 1 - F2 := by linarith
  have hpos : 0 < 2 * pp * pm := by positivity
  exact ⟨hid, hbound, hpos⟩

/-- Site-basis projector `|n⟩⟨n|` on `ZMod L`. -/
def siteProj (L : ℕ) (n : ZMod L) : Matrix (ZMod L) (ZMod L) ℂ :=
  fun r c => if r = n ∧ c = n then 1 else 0

lemma trace_siteProj_mul (L : ℕ) [NeZero L] (n : ZMod L) (σ : Matrix (ZMod L) (ZMod L) ℂ) :
    (siteProj L n * σ).trace = σ n n := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, siteProj]
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single n]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun x _ => ?_
    simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma siteProj_mul_right_mul (L : ℕ) [NeZero L] (n : ZMod L) (A B : Matrix (ZMod L) (ZMod L) ℂ) :
    (A * siteProj L n * B) n n = A n n * B n n := by
  simp only [Matrix.mul_apply, siteProj]
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single n]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have h0 : (∑ y : ZMod L, A n y * (if y = n ∧ x = n then (1 : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun y _ => ?_
      simp [hx]
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma gramMat_mul_gramMat_trace (D : ZGradedDilation L E) :
    (D.gramMat * D.gramMat).trace =
      ∑ j : Branch, ∑ k : Branch,
        (D.p j : ℂ) * (D.p k : ℂ) * (D.overlap j k * D.overlap k j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hterm : ∀ e₁ e₂ : E, D.gramMat e₁ e₂ * D.gramMat e₂ e₁ =
      ∑ j : Branch, ∑ k : Branch,
        ((D.p j : ℂ) * (D.p k : ℂ)) *
          ((star (D.φ k e₁) * D.φ j e₁) * (star (D.φ j e₂) * D.φ k e₂)) := by
    intro e₁ e₂
    simp only [gramMat]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  simp_rw [hterm]
  have hswap1 : ∀ e₁ : E,
      (∑ e₂ : E, ∑ j : Branch, ∑ k : Branch,
        ((D.p j : ℂ) * (D.p k : ℂ)) *
          ((star (D.φ k e₁) * D.φ j e₁) * (star (D.φ j e₂) * D.φ k e₂))) =
      ∑ j : Branch, ∑ k : Branch, ∑ e₂ : E,
        ((D.p j : ℂ) * (D.p k : ℂ)) *
          ((star (D.φ k e₁) * D.φ j e₁) * (star (D.φ j e₂) * D.φ k e₂)) := by
    intro e₁
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
  simp_rw [hswap1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [overlap, innerC]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e₂ _ => Finset.sum_congr rfl fun e₁ _ => ?_
  ring

private lemma gramMat_mul_gramMat_trace_re (D : ZGradedDilation L E) :
    ((D.gramMat * D.gramMat).trace).re =
      ∑ j : Branch, ∑ k : Branch, D.p j * D.p k * Complex.normSq (D.overlap j k) := by
  rw [D.gramMat_mul_gramMat_trace]
  simp only [finset_sum_complex_re]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkj : D.overlap k j = star (D.overlap j k) := (D.overlap_conj_symm j k).symm
  rw [hkj]
  have hns : (D.overlap j k * star (D.overlap j k)).re = Complex.normSq (D.overlap j k) := by
    simp [Complex.normSq_apply]
  have him : (D.overlap j k * star (D.overlap j k)).im = 0 := by
    simp [Complex.mul_im]; ring
  have hp_re : ((D.p j : ℂ) * (D.p k : ℂ)).re = D.p j * D.p k := by simp
  have hp_im : ((D.p j : ℂ) * (D.p k : ℂ)).im = 0 := by simp
  rw [Complex.mul_re, hp_re, hp_im, hns, him]
  ring

private lemma kraus_inner_zero_eq_gram (D : ZGradedDilation L E) (hL : 5 ≤ L) (e e' : E) :
    ((D.krausOp e)ᴴ * D.krausOp e') 0 0 = D.gramMat e' e := by
  rw [D.krausOp_conjTranspose_mul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, gramMat]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hrow : ∀ k : Branch,
      ((Real.sqrt (D.p j) : ℂ) * (Real.sqrt (D.p k) : ℂ) * (star (D.φ j e) * D.φ k e')) *
        shiftMat L (k.toInt - j.toInt) (0 : ZMod L) (0 : ZMod L) =
      if k = j then (D.p j : ℂ) * D.φ j e' * star (D.φ j e) else 0 := by
    intro k
    have hk_bounds : -2 ≤ k.toInt - j.toInt ∧ k.toInt - j.toInt ≤ 2 := by
      cases j <;> cases k <;> simp
    have heval := shiftMat_eval_zero_col hL (a := 0) (d := k.toInt - j.toInt)
      ⟨by norm_num, by norm_num⟩ hk_bounds
    have h0 : ((0 : ℤ) : ZMod L) = 0 := by simp
    rw [h0] at heval
    rw [heval]
    by_cases hkj : k = j
    · subst hkj
      have hsq : (Real.sqrt (D.p k) : ℂ) * (Real.sqrt (D.p k) : ℂ) = (D.p k : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (D.hp_nonneg k)
      simp only [sub_self, ↓reduceIte, mul_one]
      calc (Real.sqrt (D.p k) : ℂ) * (Real.sqrt (D.p k) : ℂ) * (star (D.φ k e) * D.φ k e')
          = (D.p k : ℂ) * (star (D.φ k e) * D.φ k e') := by rw [hsq]
        _ = (D.p k : ℂ) * D.φ k e' * star (D.φ k e) := by ring
    · have hne : (0 : ℤ) ≠ k.toInt - j.toInt := by
        cases j <;> cases k <;> simp at hkj ⊢
      simp [hne, hkj]
  simp_rw [hrow, Finset.sum_ite_eq', Finset.mem_univ]
  simp

/-- **Theorem 3b (Exact Petz Fidelity Formula on Site State `|0⟩⟨0|`):**
    For `L ≥ 5`, the unital Petz recovery fidelity squared
    `F² = ⟨0 | Eᴴ(E(|0⟩⟨0|)) | 0⟩` equals the purity `Tr(E(|0⟩⟨0|)²)` and equals `Tr(G²)`. -/
theorem theorem3_petz_fidelity_formula (D : ZGradedDilation L E) (hL : 5 ≤ L) :
    let ρ₀ := siteProj L 0
    D.dualChannel (D.channel ρ₀) 0 0 = (D.channel ρ₀ * D.channel ρ₀).trace ∧
      (D.channel ρ₀ * D.channel ρ₀).trace = (D.gramMat * D.gramMat).trace := by
  intro ρ₀
  have h1 : D.dualChannel (D.channel ρ₀) 0 0 = (D.channel ρ₀ * D.channel ρ₀).trace := by
    rw [← trace_siteProj_mul L 0 (D.dualChannel (D.channel ρ₀))]
    change (ρ₀ * D.dualChannel (D.channel ρ₀)).trace = _
    simp only [dualChannel, Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ e : E,
        (ρ₀ * ((D.krausOp e)ᴴ * D.channel ρ₀ * D.krausOp e)).trace =
          (D.krausOp e * ρ₀ * (D.krausOp e)ᴴ * D.channel ρ₀).trace := by
      intro e
      calc (ρ₀ * ((D.krausOp e)ᴴ * D.channel ρ₀ * D.krausOp e)).trace
          = (ρ₀ * ((D.krausOp e)ᴴ * (D.channel ρ₀ * D.krausOp e))).trace := by
            simp only [Matrix.mul_assoc]
        _ = ((D.krausOp e)ᴴ * (D.channel ρ₀ * D.krausOp e) * ρ₀).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((D.channel ρ₀ * D.krausOp e) * ρ₀ * (D.krausOp e)ᴴ).trace := by
            rw [Matrix.mul_assoc (D.krausOp e)ᴴ (D.channel ρ₀ * D.krausOp e) ρ₀, Matrix.trace_mul_comm]
        _ = (D.channel ρ₀ * (D.krausOp e * ρ₀ * (D.krausOp e)ᴴ)).trace := by
            simp only [Matrix.mul_assoc]
        _ = (D.krausOp e * ρ₀ * (D.krausOp e)ᴴ * D.channel ρ₀).trace :=
            Matrix.trace_mul_comm _ _
    simp_rw [hterm]
    rw [← Matrix.trace_sum, ← Finset.sum_mul]
    rfl
  have h2 : (D.channel ρ₀ * D.channel ρ₀).trace = (D.gramMat * D.gramMat).trace := by
    simp only [channel]
    rw [Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ e e' : E,
        ((D.krausOp e * ρ₀ * (D.krausOp e)ᴴ) * (D.krausOp e' * ρ₀ * (D.krausOp e')ᴴ)).trace =
          D.gramMat e' e * D.gramMat e e' := by
      intro e e'
      calc ((D.krausOp e * ρ₀ * (D.krausOp e)ᴴ) * (D.krausOp e' * ρ₀ * (D.krausOp e')ᴴ)).trace
          = (ρ₀ * ((D.krausOp e)ᴴ * D.krausOp e' * ρ₀ * (D.krausOp e')ᴴ * D.krausOp e)).trace := by
            rw [Matrix.mul_assoc (D.krausOp e) ρ₀ (D.krausOp e)ᴴ]
            rw [Matrix.mul_assoc (D.krausOp e) (ρ₀ * (D.krausOp e)ᴴ) _]
            rw [Matrix.trace_mul_comm (D.krausOp e) _]
            simp only [Matrix.mul_assoc]
        _ = ((D.krausOp e)ᴴ * D.krausOp e' * ρ₀ * ((D.krausOp e')ᴴ * D.krausOp e)) 0 0 := by
            rw [trace_siteProj_mul]
            simp only [Matrix.mul_assoc]
        _ = ((D.krausOp e)ᴴ * D.krausOp e') 0 0 * ((D.krausOp e')ᴴ * D.krausOp e) 0 0 := by
            exact siteProj_mul_right_mul L 0 ((D.krausOp e)ᴴ * D.krausOp e') ((D.krausOp e')ᴴ * D.krausOp e)
        _ = D.gramMat e' e * D.gramMat e e' := by
            rw [D.kraus_inner_zero_eq_gram hL e e', D.kraus_inner_zero_eq_gram hL e' e]
    simp_rw [hterm]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_comm]
  exact ⟨h1, h2⟩

/-- **Theorem 3c (Exact Petz Irreversibility Bound under Stinespring Isometry, `L ≥ 5`):**
    For ANY isometric `ZGradedDilation L E` (`Vᴴ * V = 1`, `L ≥ 5`, `p_0 ≥ 0`, `p_+, p_- > 0`),
    without any auxiliary parameterization assumption, the unital Petz recovery fidelity satisfies
    `F² = Tr(G²) ≤ p_0² + p_+² + p_-² + 4 p_0 p_+ p_- / (p_+ + p_-) ≤ 1 - 2 p_+ p_-`,
    so `1 - F² ≥ 2 p_+ p_- > 0` strictly! -/
theorem theorem3_petz_irreversibility (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (h_iso : (D.stinespringV)ᴴ * D.stinespringV = 1) :
    let F2 := (D.dualChannel (D.channel (siteProj L 0)) 0 0).re
    F2 ≤ D.p .plus ^ 2 + D.p .zero ^ 2 + D.p .minus ^ 2 +
        4 * D.p .zero * D.p .plus * D.p .minus / (D.p .plus + D.p .minus) ∧
      2 * D.p .plus * D.p .minus ≤ 1 - F2 ∧
      0 < 2 * D.p .plus * D.p .minus := by
  intro F2
  have hformula := D.theorem3_petz_fidelity_formula hL
  have hF2_eq : F2 = ((D.gramMat * D.gramMat).trace).re := by
    dsimp [F2]
    rw [hformula.1, hformula.2]
  rw [hF2_eq, D.gramMat_mul_gramMat_trace_re]
  have hiso_cond := (D.theorem1_stinespring_isometry_iff_general hL).mp h_iso
  have hm_mp : D.overlap .minus .plus = 0 := hiso_cond.1
  have hm_pm : D.overlap .plus .minus = 0 := by
    rw [← D.overlap_conj_symm, hm_mp, star_zero]
  have hm_11 : Complex.normSq (D.overlap .plus .plus) = 1 := by
    rw [D.overlap_self, Complex.normSq_one]
  have hm_00 : Complex.normSq (D.overlap .zero .zero) = 1 := by
    rw [D.overlap_self, Complex.normSq_one]
  have hm_mm : Complex.normSq (D.overlap .minus .minus) = 1 := by
    rw [D.overlap_self, Complex.normSq_one]
  have hns_symm : ∀ j k, Complex.normSq (D.overlap j k) = Complex.normSq (D.overlap k j) := by
    intro j k
    rw [← D.overlap_conj_symm]
    exact Complex.normSq_conj (D.overlap k j)
  have hexpand :
      (∑ j : Branch, ∑ k : Branch, D.p j * D.p k * Complex.normSq (D.overlap j k)) =
      D.p .plus ^ 2 + D.p .zero ^ 2 + D.p .minus ^ 2 +
        2 * D.p .zero * (D.p .plus * Complex.normSq (D.overlap .plus .zero) +
          D.p .minus * Complex.normSq (D.overlap .minus .zero)) := by
    simp only [Branch.sum_univ_real, hm_11, hm_00, hm_mm, hm_mp, hm_pm, Complex.normSq_zero,
      mul_one, mul_zero, add_zero, zero_add]
    have h0p : Complex.normSq (D.overlap .zero .plus) = Complex.normSq (D.overlap .plus .zero) :=
      hns_symm .zero .plus
    have h0m : Complex.normSq (D.overlap .zero .minus) = Complex.normSq (D.overlap .minus .zero) :=
      hns_symm .zero .minus
    rw [h0p, h0m]
    ring
  rw [hexpand]
  have hpp_pm_pos : 0 < D.p .plus + D.p .minus := add_pos D.hp_pos_plus D.hp_pos_minus
  have h_cross_bound :
      2 * D.p .zero * (D.p .plus * Complex.normSq (D.overlap .plus .zero) +
          D.p .minus * Complex.normSq (D.overlap .minus .zero)) ≤
        4 * D.p .zero * D.p .plus * D.p .minus / (D.p .plus + D.p .minus) := by
    rcases eq_or_lt_of_le (D.hp_nonneg .zero) with hp0_zero | hp0_pos
    · rw [← hp0_zero]; norm_num
    · have hsqrt0 : (Real.sqrt (D.p .zero) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr hp0_pos).ne'
      have hlin : (Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero) +
          (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero = 0 :=
        (mul_eq_zero.mp hiso_cond.2).resolve_left hsqrt0
      have heq_c : (Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero) =
          -((Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero) :=
        eq_neg_of_add_eq_zero_left hlin
      have hns_eq : D.p .plus * Complex.normSq (D.overlap .plus .zero) =
          D.p .minus * Complex.normSq (D.overlap .minus .zero) := by
        have hns := congrArg Complex.normSq heq_c
        simp only [Complex.normSq_neg, Complex.normSq_mul, Complex.normSq_ofReal] at hns
        have hconj : Complex.normSq (star (D.overlap .plus .zero)) =
            Complex.normSq (D.overlap .plus .zero) :=
          Complex.normSq_conj (D.overlap .plus .zero)
        rw [hconj] at hns
        have hp1 : Real.sqrt (D.p .plus) * Real.sqrt (D.p .plus) = D.p .plus :=
          Real.mul_self_sqrt D.hp_pos_plus.le
        have hm1 : Real.sqrt (D.p .minus) * Real.sqrt (D.p .minus) = D.p .minus :=
          Real.mul_self_sqrt D.hp_pos_minus.le
        rw [hp1, hm1] at hns
        exact hns
      have hbessel : Complex.normSq (D.overlap .plus .zero) +
          Complex.normSq (D.overlap .minus .zero) ≤ 1 := by
        have hb := bessel_two_orthonormal (D.φ .plus) (D.φ .minus) (D.φ .zero)
          (D.hφ_norm .plus) (D.hφ_norm .minus) hm_pm
        have hnorm0 : (innerC (D.φ .zero) (D.φ .zero)).re = 1 := by
          rw [D.hφ_norm .zero]; simp
        rw [hnorm0] at hb
        exact hb
      let z : ℝ := D.p .plus * Complex.normSq (D.overlap .plus .zero)
      have hz_sum : z * (D.p .plus + D.p .minus) ≤ D.p .plus * D.p .minus := by
        have h1 : z * (D.p .plus + D.p .minus) =
            D.p .plus * D.p .minus *
              (Complex.normSq (D.overlap .plus .zero) + Complex.normSq (D.overlap .minus .zero)) := by
          have hz1 : z = D.p .plus * Complex.normSq (D.overlap .plus .zero) := rfl
          have hz2 : z = D.p .minus * Complex.normSq (D.overlap .minus .zero) := hns_eq
          linarith [show z * D.p .plus + z * D.p .minus =
              (D.p .minus * Complex.normSq (D.overlap .minus .zero)) * D.p .plus +
              (D.p .plus * Complex.normSq (D.overlap .plus .zero)) * D.p .minus by
                rw [← hz2, ← hz1]]
        rw [h1]
        nlinarith [mul_pos D.hp_pos_plus D.hp_pos_minus]
      have hz_div : z ≤ D.p .plus * D.p .minus / (D.p .plus + D.p .minus) :=
        (le_div_iff₀ hpp_pm_pos).mpr hz_sum
      have hterm_eq : D.p .plus * Complex.normSq (D.overlap .plus .zero) +
          D.p .minus * Complex.normSq (D.overlap .minus .zero) = 2 * z := by
        dsimp [z]; linarith
      rw [hterm_eq]
      have hmul : 2 * D.p .zero * (2 * z) ≤
          2 * D.p .zero * (2 * (D.p .plus * D.p .minus / (D.p .plus + D.p .minus))) := by
        gcongr
      calc 2 * D.p .zero * (2 * z)
          ≤ 2 * D.p .zero * (2 * (D.p .plus * D.p .minus / (D.p .plus + D.p .minus))) := hmul
        _ = 4 * D.p .zero * D.p .plus * D.p .minus / (D.p .plus + D.p .minus) := by ring
  have h_upper_bound :
      D.p .plus ^ 2 + D.p .zero ^ 2 + D.p .minus ^ 2 +
        2 * D.p .zero * (D.p .plus * Complex.normSq (D.overlap .plus .zero) +
          D.p .minus * Complex.normSq (D.overlap .minus .zero)) ≤
      D.p .plus ^ 2 + D.p .zero ^ 2 + D.p .minus ^ 2 +
        4 * D.p .zero * D.p .plus * D.p .minus / (D.p .plus + D.p .minus) := by
    linarith
  have h_deficit_id :
      1 - (D.p .plus ^ 2 + D.p .zero ^ 2 + D.p .minus ^ 2 +
          4 * D.p .zero * D.p .plus * D.p .minus / (D.p .plus + D.p .minus)) =
        2 * D.p .plus * D.p .minus +
          2 * D.p .zero * (D.p .plus ^ 2 + D.p .minus ^ 2) / (D.p .plus + D.p .minus) := by
    have h1 : (1 : ℝ) = (D.p .plus + D.p .zero + D.p .minus) ^ 2 := by
      rw [D.hp_sum]; norm_num
    conv_lhs => rw [h1]
    field_simp [hpp_pm_pos.ne']
    ring
  have h_extra_nonneg :
      0 ≤ 2 * D.p .zero * (D.p .plus ^ 2 + D.p .minus ^ 2) / (D.p .plus + D.p .minus) := by
    have hp0 := D.hp_nonneg .zero
    positivity
  have h_drop :
      2 * D.p .plus * D.p .minus ≤
        1 - (D.p .plus ^ 2 + D.p .zero ^ 2 + D.p .minus ^ 2 +
          2 * D.p .zero * (D.p .plus * Complex.normSq (D.overlap .plus .zero) +
            D.p .minus * Complex.normSq (D.overlap .minus .zero))) := by
    linarith
  have h_pos : 0 < 2 * D.p .plus * D.p .minus := by
    have hp := D.hp_pos_plus
    have hm := D.hp_pos_minus
    positivity
  exact ⟨h_upper_bound, h_drop, h_pos⟩

/-- **Theorem 2c (Impossibility of Single-Unitary Kraus Representation):**
    For any isometric `ZGradedDilation L E` (`L ≥ 5`) and any unitary matrix `U`,
    the single-Kraus unitary channel `ρ ↦ U ρ Uᴴ` cannot equal `D.channel`
    (its purity on `|0⟩⟨0|` is `1`, whereas `D.channel(|0⟩⟨0|)` has purity `< 1`). -/
theorem theorem2_no_single_unitary_kraus (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (h_iso : (D.stinespringV)ᴴ * D.stinespringV = 1)
    (U : Matrix (ZMod L) (ZMod L) ℂ) (hU : Uᴴ * U = 1) :
    D.channel ≠ fun ρ => U * ρ * Uᴴ := by
  intro heq
  let ρ₀ := siteProj L 0
  have h_unitary_purity : ((U * ρ₀ * Uᴴ) * (U * ρ₀ * Uᴴ)).trace = 1 := by
    calc ((U * ρ₀ * Uᴴ) * (U * ρ₀ * Uᴴ)).trace
        = (U * ρ₀ * (Uᴴ * U) * ρ₀ * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U * ρ₀ * ρ₀ * Uᴴ).trace := by rw [hU, Matrix.mul_one]
      _ = (U * (ρ₀ * ρ₀) * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * (ρ₀ * ρ₀))).trace := Matrix.trace_mul_comm (U * (ρ₀ * ρ₀)) Uᴴ
      _ = ((Uᴴ * U) * (ρ₀ * ρ₀)).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ₀ * ρ₀).trace := by rw [hU, Matrix.one_mul]
      _ = ρ₀ 0 0 := trace_siteProj_mul L 0 ρ₀
      _ = 1 := by simp [ρ₀, siteProj]
  have h_ch_eq : (D.channel ρ₀ * D.channel ρ₀).trace = 1 := by
    rw [heq]; exact h_unitary_purity
  have h_irrev := D.theorem3_petz_irreversibility hL h_iso
  have h_fid := D.theorem3_petz_fidelity_formula hL
  have hF2_eq_one : (D.dualChannel (D.channel ρ₀) 0 0).re = 1 := by
    rw [h_fid.1, h_ch_eq, Complex.one_re]
  linarith [h_irrev.2.1, h_irrev.2.2]

end ZGradedDilation

/-! ### Theorem 4: Hermitian Lamb-Shift / Coherent Commutator Generator -/

section CoherentGenerator

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Matrix commutator `[A, B] = A * B - B * A`. -/
def commutator (A B : Matrix α α ℂ) : Matrix α α ℂ :=
  A * B - B * A

/-- Coherent Hamiltonian / Lamb-shift generator `E_int(ρ) = -i [H, ρ]`. -/
def coherentGen (H ρ : Matrix α α ℂ) : Matrix α α ℂ :=
  (-Complex.I) • commutator H ρ

/-- **Theorem 4a (Trace Preservation / Trace Annihilation):**
    For ANY matrices `H, ρ`, `Tr(E_int(ρ)) = 0`. -/
theorem theorem4_coherent_generator_trace_zero (H ρ : Matrix α α ℂ) :
    (coherentGen H ρ).trace = 0 := by
  simp only [coherentGen, commutator, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  rw [Matrix.trace_mul_comm H ρ, sub_self, mul_zero]

/-- **Theorem 4b (Adjoint Covariance / Hermiticity Preservation):**
    Whenever `Hᴴ = H` is Hermitian, `(E_int(ρ))ᴴ = E_int(ρᴴ)` for every `ρ`,
    and in particular `ρᴴ = ρ → (E_int(ρ))ᴴ = E_int(ρ)`. -/
theorem theorem4_coherent_generator_conjTranspose (H ρ : Matrix α α ℂ)
    (hH : Hᴴ = H) :
    (coherentGen H ρ)ᴴ = coherentGen H (ρᴴ) := by
  simp only [coherentGen, commutator, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, hH]
  have hstar : star (-Complex.I) = Complex.I := by simp
  rw [hstar]
  ext r c
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem theorem4_coherent_generator_preserves_hermitian (H ρ : Matrix α α ℂ)
    (hH : Hᴴ = H) (hρ : ρᴴ = ρ) :
    (coherentGen H ρ)ᴴ = coherentGen H ρ := by
  rw [theorem4_coherent_generator_conjTranspose H ρ hH, hρ]

end CoherentGenerator

namespace ZGradedDilation

variable {L : ℕ} {E : Type*} [NeZero L] [Fintype E] [DecidableEq E]

/-- Diagonal (incoherent jump) part of the W1B channel:
    `E_diag(ρ) = p_0 ρ + p_+ S_+ ρ S_- + p_- S_- ρ S_+`. -/
def channelDiag (D : ZGradedDilation L E) (ρ : Matrix (ZMod L) (ZMod L) ℂ) :
    Matrix (ZMod L) (ZMod L) ℂ :=
  (D.p .zero : ℂ) • ρ +
    (D.p .plus : ℂ) • (shiftMat L 1 * ρ * shiftMat L (-1)) +
    (D.p .minus : ℂ) • (shiftMat L (-1) * ρ * shiftMat L 1)

/-- Effective Lamb-shift coupling `c_tilde = √(p_0 p_+) star(M_{+0})`. -/
def cTilde (D : ZGradedDilation L E) : ℂ :=
  (Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero)

/-- Effective Lamb-shift Hamiltonian `H_eff = i a (S_+ - S_-) - b (S_+ + S_-)`
    where `a = Re(c_tilde)` and `b = Im(c_tilde)`. -/
def effectiveHam (D : ZGradedDilation L E) : Matrix (ZMod L) (ZMod L) ℂ :=
  (Complex.I * ((D.cTilde).re : ℂ)) • (shiftMat L 1 - shiftMat L (-1)) -
    ((D.cTilde).im : ℂ) • (shiftMat L 1 + shiftMat L (-1))

/-- **Theorem 4c (Strict Hermiticity of W1B Effective Hamiltonian `H_eff`):** -/
theorem theorem4_effectiveHam_hermitian (D : ZGradedDilation L E) :
    (D.effectiveHam)ᴴ = D.effectiveHam := by
  simp only [effectiveHam, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, shiftMat_conjTranspose]
  have h1 : star (Complex.I * ((D.cTilde).re : ℂ)) = -(Complex.I * ((D.cTilde).re : ℂ)) := by
    simp [Complex.star_def]
  have h2 : star ((D.cTilde).im : ℂ) = ((D.cTilde).im : ℂ) := by
    simp [Complex.star_def]
  rw [h1, h2]
  ext r c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Theorem 4d (Exact W1B Channel Decomposition `E(ρ) = E_diag(ρ) - i [H_eff, ρ]`):**
    Under Stinespring isometry (`Vᴴ V = 1`, `L ≥ 5`), the full channel splits cleanly
    into the diagonal shift-jump channel plus the Hermitian Lamb-shift commutator. -/
theorem theorem4_w1b_channel_decomposition (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (h_iso : (D.stinespringV)ᴴ * D.stinespringV = 1)
    (ρ : Matrix (ZMod L) (ZMod L) ℂ) :
    D.channel ρ = D.channelDiag ρ + coherentGen D.effectiveHam ρ := by
  have hiso_cond := (D.theorem1_stinespring_isometry_iff_general hL).mp h_iso
  have hm_mp : D.overlap .minus .plus = 0 := hiso_cond.1
  have hm_pm : D.overlap .plus .minus = 0 := by
    rw [← D.overlap_conj_symm, hm_mp, star_zero]
  have h_expand_channel : D.channel ρ =
      ∑ j : Branch, ∑ k : Branch,
        ((Real.sqrt (D.p j) : ℂ) * (Real.sqrt (D.p k) : ℂ) * D.overlap k j) •
          (shiftMat L j.toInt * ρ * (shiftMat L k.toInt)ᴴ) := by
    have hK : ∀ e : E, D.krausOp e * ρ * (D.krausOp e)ᴴ =
        ∑ j : Branch, ∑ k : Branch,
          ((Real.sqrt (D.p j) : ℂ) * (Real.sqrt (D.p k) : ℂ) * (star (D.φ k e) * D.φ j e)) •
            (shiftMat L j.toInt * ρ * (shiftMat L k.toInt)ᴴ) := by
      intro e
      simp only [krausOp, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
      rw [Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    simp only [channel]
    simp_rw [hK]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [overlap, innerC, Finset.mul_sum]
  rw [h_expand_channel]
  simp only [Branch.sum_univ, Branch.toInt_plus, Branch.toInt_zero, Branch.toInt_minus,
    shiftMat_zero, shiftMat_conjTranspose, Matrix.one_mul,
    D.overlap_self, hm_mp, hm_pm, mul_zero, zero_smul]
  have h_sqrt_sq : ∀ k, (Real.sqrt (D.p k) : ℂ) * (Real.sqrt (D.p k) : ℂ) = (D.p k : ℂ) := by
    intro k
    exact_mod_cast Real.mul_self_sqrt (D.hp_nonneg k)
  have h0p : D.overlap .zero .plus = star (D.overlap .plus .zero) := by rw [D.overlap_conj_symm]
  have h0m : D.overlap .zero .minus = star (D.overlap .minus .zero) := by rw [D.overlap_conj_symm]
  have h_ctilde : (Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .zero .plus =
      D.cTilde := by
    rw [h0p, cTilde]; ring
  have h_ctilde_star : (Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * D.overlap .plus .zero =
      star D.cTilde := by
    simp only [cTilde, star_mul, Complex.star_def, Complex.conj_ofReal]
    have hss : (starRingEnd ℂ) ((starRingEnd ℂ) (D.overlap .plus .zero)) = D.overlap .plus .zero :=
      star_star _
    rw [hss]
    ring
  have h_minus_zero :
      (Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero =
        -D.cTilde := by
    have hlin := hiso_cond.2
    rw [mul_add] at hlin
    have h1 : (Real.sqrt (D.p .zero) : ℂ) * ((Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero)) =
        D.cTilde := by simp [cTilde]; ring
    have h2 : (Real.sqrt (D.p .zero) : ℂ) * ((Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero) =
        (Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero := by ring
    rw [h1, h2] at hlin
    exact eq_neg_of_add_eq_zero_right hlin
  have h_zero_minus :
      (Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .zero .minus =
        -(star D.cTilde) := by
    have hstar := congrArg star h_minus_zero
    simp only [star_mul, star_neg, Complex.star_def, Complex.conj_ofReal] at hstar
    rw [h0m]
    calc (Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * star (D.overlap .minus .zero)
        = star (D.overlap .minus .zero) * ((Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ)) := by
            ring
      _ = -(star D.cTilde) := hstar
  have h_minus_i_Ham : (-Complex.I) • D.effectiveHam =
      D.cTilde • shiftMat L 1 - (star D.cTilde) • shiftMat L (-1) := by
    have hc_re_im : D.cTilde = (D.cTilde.re : ℂ) + (D.cTilde.im : ℂ) * Complex.I :=
      (Complex.re_add_im D.cTilde).symm
    have hstar_re_im : star D.cTilde = (D.cTilde.re : ℂ) - (D.cTilde.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have hi2 : -Complex.I * (Complex.I * (D.cTilde.re : ℂ)) = (D.cTilde.re : ℂ) := by
      calc -Complex.I * (Complex.I * (D.cTilde.re : ℂ))
          = -(Complex.I * Complex.I) * (D.cTilde.re : ℂ) := by ring
        _ = -(-1) * (D.cTilde.re : ℂ) := by rw [Complex.I_mul_I]
        _ = (D.cTilde.re : ℂ) := by ring
    ext r c
    simp only [effectiveHam, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    calc (-Complex.I) * ((Complex.I * (D.cTilde.re : ℂ)) * (shiftMat L 1 r c - shiftMat L (-1) r c) -
          (D.cTilde.im : ℂ) * (shiftMat L 1 r c + shiftMat L (-1) r c))
        = (-Complex.I * (Complex.I * (D.cTilde.re : ℂ))) * (shiftMat L 1 r c - shiftMat L (-1) r c) +
            (D.cTilde.im : ℂ) * Complex.I * (shiftMat L 1 r c + shiftMat L (-1) r c) := by ring
      _ = (D.cTilde.re : ℂ) * (shiftMat L 1 r c - shiftMat L (-1) r c) +
            (D.cTilde.im : ℂ) * Complex.I * (shiftMat L 1 r c + shiftMat L (-1) r c) := by rw [hi2]
      _ = ((D.cTilde.re : ℂ) + (D.cTilde.im : ℂ) * Complex.I) * shiftMat L 1 r c -
            ((D.cTilde.re : ℂ) - (D.cTilde.im : ℂ) * Complex.I) * shiftMat L (-1) r c := by ring
      _ = D.cTilde * shiftMat L 1 r c - star D.cTilde * shiftMat L (-1) r c := by
            rw [← hc_re_im, ← hstar_re_im]
  have h_coh_expand :
      coherentGen D.effectiveHam ρ =
        D.cTilde • (shiftMat L 1 * ρ - ρ * shiftMat L 1) -
          (star D.cTilde) • (shiftMat L (-1) * ρ - ρ * shiftMat L (-1)) := by
    calc coherentGen D.effectiveHam ρ
        = (-Complex.I) • (D.effectiveHam * ρ - ρ * D.effectiveHam) := rfl
      _ = ((-Complex.I) • D.effectiveHam) * ρ - ρ * ((-Complex.I) • D.effectiveHam) := by
            simp [smul_sub]
      _ = (D.cTilde • shiftMat L 1 - (star D.cTilde) • shiftMat L (-1)) * ρ -
            ρ * (D.cTilde • shiftMat L 1 - (star D.cTilde) • shiftMat L (-1)) := by
            rw [h_minus_i_Ham]
      _ = D.cTilde • (shiftMat L 1 * ρ - ρ * shiftMat L 1) -
            (star D.cTilde) • (shiftMat L (-1) * ρ - ρ * shiftMat L (-1)) := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
            abel
  rw [h_coh_expand, h_ctilde, h_ctilde_star, h_minus_zero, h_zero_minus]
  simp only [h_sqrt_sq, mul_one, neg_zero, neg_neg, shiftMat_zero,
    channelDiag, smul_sub, neg_smul]
  abel

/-- **Theorem 4e (Unconditional Unitality `E(1) = 1`):**
    Under Stinespring isometry (`L ≥ 5`), `E(I) = I` unconditionally for all `p_k, γ, φ`. -/
theorem theorem4_unconditional_unitality (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (h_iso : (D.stinespringV)ᴴ * D.stinespringV = 1) :
    D.channel 1 = 1 := by
  rw [D.theorem4_w1b_channel_decomposition hL h_iso 1]
  have hcoh : coherentGen D.effectiveHam (1 : Matrix (ZMod L) (ZMod L) ℂ) = 0 := by
    simp [coherentGen, commutator]
  rw [hcoh, add_zero, channelDiag]
  simp only [Matrix.mul_one, shiftMat_mul, show (1 : ℤ) + (-1) = 0 by norm_num,
    show (-1 : ℤ) + 1 = 0 by norm_num, shiftMat_zero, ← add_smul]
  have hsum : (D.p .zero : ℂ) + (D.p .plus : ℂ) + (D.p .minus : ℂ) = 1 := by
    exact_mod_cast (show D.p .zero + D.p .plus + D.p .minus = 1 by linarith [D.hp_sum])
  rw [hsum, one_smul]

end ZGradedDilation

/-! ### 5. (G2) Affine-Monotone Ancilla Functional & Gauge-Covariant Grading -/

section G2GradingAndIntertwining

/-- **(G2) Affine-monotone ancilla dimension increment** `Δd(k) = c - k`. -/
def deltaD (c k : ℤ) : ℤ := c - k

/-- **(G2) Microstate volume** `Ω_k = b^(c - k)`. -/
def omegaVol (b : ℝ) (c k : ℤ) : ℝ := b ^ (c - k)

theorem g2_deltaD_nonneg (c : ℤ) (k : Branch) (hc : 1 ≤ c) :
    0 ≤ deltaD c k.toInt := by
  cases k <;> simp [deltaD] <;> omega

theorem g2_deltaD_strictAnti (c : ℤ) {j k : ℤ} (hjk : j < k) :
    deltaD c k < deltaD c j := by
  simp only [deltaD]; omega

theorem g2_deltaD_add_closure (c₁ c₂ k₁ k₂ : ℤ) :
    deltaD (c₁ + c₂) (k₁ + k₂) = deltaD c₁ k₁ + deltaD c₂ k₂ := by
  simp only [deltaD]; ring

theorem g2_omegaVol_pos {b : ℝ} (hb : 0 < b) (c k : ℤ) :
    0 < omegaVol b c k :=
  zpow_pos hb (c - k)

theorem g2_omegaVol_mul_closure {b : ℝ} (hb : b ≠ 0) (c₁ c₂ k₁ k₂ : ℤ) :
    omegaVol b (c₁ + c₂) (k₁ + k₂) = omegaVol b c₁ k₁ * omegaVol b c₂ k₂ := by
  simp only [omegaVol]
  rw [show (c₁ + c₂) - (k₁ + k₂) = (c₁ - k₁) + (c₂ - k₂) by ring, zpow_add₀ hb]

theorem g2_omegaVol_ratio {b : ℝ} (hb : b ≠ 0) (c k : ℤ) :
    omegaVol b c k / omegaVol b c (-k) = b ^ (-2 * k) := by
  simp only [omegaVol]
  rw [← zpow_sub₀ hb]
  congr 1
  ring

theorem g2_setspace_regimeA_weights :
    omegaVol 2 1 1 / 7 = 1 / 7 ∧
    omegaVol 2 1 0 / 7 = 2 / 7 ∧
    omegaVol 2 1 (-1) / 7 = 4 / 7 ∧
    (omegaVol 2 1 1 + omegaVol 2 1 0 + omegaVol 2 1 (-1)) / 7 = 1 := by
  norm_num [omegaVol]

/-- Weyl-Heisenberg gauge grading operator `Z_ζ = diag(ζ^m)` on `ZMod L`. -/
def gaugeOp (L : ℕ) (ζ : ℂ) : Matrix (ZMod L) (ZMod L) ℂ :=
  Matrix.diagonal (fun m : ZMod L => ζ ^ m.val)

private lemma star_zpow_mul_self {ζ : ℂ} (hζ : star ζ * ζ = 1) (k : ℤ) :
    star (ζ ^ k) * (ζ ^ k) = 1 := by
  have hne : ζ ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hζ; exact zero_ne_one hζ
  have hstar : star ζ = ζ⁻¹ := by
    calc star ζ = star ζ * (ζ * ζ⁻¹) := by rw [mul_inv_cancel₀ hne, mul_one]
      _ = (star ζ * ζ) * ζ⁻¹ := by ring
      _ = ζ⁻¹ := by rw [hζ, one_mul]
  have hsz : star (ζ ^ k) = (star ζ) ^ k := by
    cases k with
    | ofNat n => simp [star_pow]
    | negSucc n =>
      simp only [zpow_negSucc, star_inv₀, star_pow]
  rw [hsz, hstar, ← mul_zpow, inv_mul_cancel₀ hne, _root_.one_zpow]

private lemma zpow_eq_of_zmod_eq (L : ℕ) [NeZero L] (ζ : ℂ) (hζ_ne : ζ ≠ 0)
    (hζ_L : ζ ^ L = 1) {a b : ℤ} (hab : (a : ZMod L) = (b : ZMod L)) :
    ζ ^ a = ζ ^ b := by
  have hdvd : (L : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp hab
  rcases hdvd with ⟨q, hq⟩
  have hba : b = a + (L : ℤ) * q := by linarith
  rw [hba, zpow_add₀ hζ_ne, _root_.zpow_mul, zpow_natCast, hζ_L, _root_.one_zpow, mul_one]

lemma gaugeOp_unitary (L : ℕ) [NeZero L] (ζ : ℂ) (hζ : star ζ * ζ = 1) :
    (gaugeOp L ζ)ᴴ * gaugeOp L ζ = 1 ∧ gaugeOp L ζ * (gaugeOp L ζ)ᴴ = 1 := by
  have hnorm : ∀ m : ZMod L, star (ζ ^ m.val) * (ζ ^ m.val) = 1 := fun m => by
    simpa only [zpow_natCast] using star_zpow_mul_self hζ (m.val : ℤ)
  constructor <;>
  · ext r c
    simp only [gaugeOp, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [Finset.sum_eq_single r]
      · simp only [↓reduceIte]
        first | exact hnorm r | (rw [mul_comm]; exact hnorm r)
      · intro x _ hx
        simp only [hx, Ne.symm hx, ↓reduceIte, star_zero, mul_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero]
      · simp [hrc]
      · intro x _
        by_cases hrx : r = x
        · subst hrx
          simp only [hrc, Ne.symm hrc, ↓reduceIte, star_zero, mul_zero, zero_mul]
        · simp only [hrx, Ne.symm hrx, ↓reduceIte, star_zero, mul_zero, zero_mul]

/-- **(G2) Gauge-Covariant Shift Intertwining:**
    For any unit-modulus `L`-th root of unity `ζ`, `Z_ζ S_k Z_ζᴴ = ζ^k S_k`. -/
theorem g2_gauge_intertwining_shift (L : ℕ) [NeZero L] (ζ : ℂ)
    (hζ_unit : star ζ * ζ = 1) (hζ_L : ζ ^ L = 1) (k : ℤ) :
    gaugeOp L ζ * shiftMat L k * (gaugeOp L ζ)ᴴ = (ζ ^ k) • shiftMat L k := by
  have hζ_ne : ζ ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hζ_unit; exact zero_ne_one hζ_unit
  have hstar : star ζ = ζ⁻¹ := by
    calc star ζ = star ζ * (ζ * ζ⁻¹) := by rw [mul_inv_cancel₀ hζ_ne, mul_one]
      _ = (star ζ * ζ) * ζ⁻¹ := by ring
      _ = ζ⁻¹ := by rw [hζ_unit, one_mul]
  ext r c
  simp only [gaugeOp, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single c]
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte, shiftMat]
      split_ifs with hrc
      · have hmod : ((r.val : ℤ) : ZMod L) = ((c.val + k : ℤ) : ZMod L) := by
          push_cast
          simpa [ZMod.natCast_zmod_val] using hrc
        have hz_eq := zpow_eq_of_zmod_eq L ζ hζ_ne hζ_L hmod
        have h1 : ζ ^ r.val = (ζ ^ (r.val : ℤ)) := (zpow_natCast ζ r.val).symm
        have h2 : star (ζ ^ c.val) = ζ ^ (-(c.val : ℤ)) := by
          rw [_root_.zpow_neg, zpow_natCast, star_pow, hstar, inv_pow]
        rw [h1, h2, hz_eq, mul_one, ← zpow_add₀ hζ_ne,
          show (c.val : ℤ) + k + -(c.val : ℤ) = k by ring, mul_one]
      · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx
    have h0 : (∑ y : ZMod L, (if r = y then ζ ^ r.val else 0) * shiftMat L k y x) *
        star (if c = x then ζ ^ c.val else 0) = 0 := by
      simp [hx.symm]
    exact h0
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Composition Closure of Gauge-Covariant Intertwining:** -/
theorem g2_intertwining_comp {α : Type*} [Fintype α] [DecidableEq α]
    (Z A B : Matrix α α ℂ) (χ₁ χ₂ : ℂ) (hZ : Zᴴ * Z = 1)
    (hA : Z * A * Zᴴ = χ₁ • A) (hB : Z * B * Zᴴ = χ₂ • B) :
    Z * (A * B) * Zᴴ = (χ₁ * χ₂) • (A * B) := by
  calc Z * (A * B) * Zᴴ
      = (Z * A) * (1 * (B * Zᴴ)) := by simp [Matrix.mul_assoc]
    _ = (Z * A) * ((Zᴴ * Z) * (B * Zᴴ)) := by rw [hZ]
    _ = (Z * A * Zᴴ) * (Z * B * Zᴴ) := by simp only [Matrix.mul_assoc]
    _ = (χ₁ • A) * (χ₂ • B) := by rw [hA, hB]
    _ = (χ₁ * χ₂) • (A * B) := by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Position grading operator `n_hat = diag(m.val)` on `ZMod L`. -/
def nHat (L : ℕ) : Matrix (ZMod L) (ZMod L) ℂ :=
  Matrix.diagonal (fun m : ZMod L => (m.val : ℂ))

/-- Standard site basis vector `|m⟩` on `ZMod L`. -/
def eVec (L : ℕ) [DecidableEq (ZMod L)] (m : ZMod L) : ZMod L → ℂ :=
  fun i => if i = m then 1 else 0

/-- **Interior Position-Grading Commutator `[n_hat, S_k] |m⟩ = k S_k |m⟩`:** -/
theorem g2_interior_position_commutator (L : ℕ) [NeZero L] (m : ZMod L)
    (hm_lo : 1 ≤ m.val) (hm_hi : m.val + 1 < L) (k : Branch) :
    (nHat L * shiftMat L k.toInt - shiftMat L k.toInt * nHat L).mulVec (eVec L m) =
      (k.toInt : ℂ) • (shiftMat L k.toInt).mulVec (eVec L m) := by
  have hshift_e : ∀ r : ZMod L, (shiftMat L k.toInt).mulVec (eVec L m) r =
      if r = m + (k.toInt : ZMod L) then 1 else 0 := by
    intro r
    simp only [Matrix.mulVec, dotProduct, shiftMat, eVec]
    rw [Finset.sum_eq_single m]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hm_val : ∀ k_int : ℤ, -1 ≤ k_int → k_int ≤ 1 →
      ((m + (k_int : ZMod L)).val : ℂ) = (m.val : ℂ) + (k_int : ℂ) := by
    intro k_int hk_lo hk_hi
    have hL_pos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hm_lt : m.val < L := ZMod.val_lt m
    interval_cases k_int
    · have hsub : m - 1 = ((m.val - 1 : ℕ) : ZMod L) := by
        have : (1 : ℕ) ≤ m.val := hm_lo
        rw [Nat.cast_sub this, ZMod.natCast_zmod_val, Nat.cast_one]
      have hval : (m + ((-1 : ℤ) : ZMod L)).val = m.val - 1 := by
        rw [show m + ((-1 : ℤ) : ZMod L) = m - 1 by rw [Int.cast_neg, Int.cast_one, sub_eq_add_neg],
          hsub, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [hval, Nat.cast_sub hm_lo, Nat.cast_one]
      push_cast; ring
    · simp
    · have hval : (m + ((1 : ℤ) : ZMod L)).val = m.val + 1 := by
        have hadd : m + ((1 : ℤ) : ZMod L) = ((m.val + 1 : ℕ) : ZMod L) := by
          push_cast; rw [ZMod.natCast_zmod_val]
        rw [hadd, ZMod.val_natCast, Nat.mod_eq_of_lt hm_hi]
      rw [hval, Nat.cast_add, Nat.cast_one]
      push_cast; ring
  have hval_k := hm_val k.toInt (by cases k <;> simp) (by cases k <;> simp)
  ext r
  simp only [Matrix.sub_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hn_shift : (nHat L).mulVec ((shiftMat L k.toInt).mulVec (eVec L m)) r =
      (r.val : ℂ) * (if r = m + (k.toInt : ZMod L) then 1 else 0) := by
    rw [Matrix.mulVec, dotProduct]
    simp_rw [nHat, Matrix.diagonal_apply, hshift_e]
    rw [Finset.sum_eq_single r]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hn_e : (nHat L).mulVec (eVec L m) = (m.val : ℂ) • eVec L m := by
    ext x
    simp only [Matrix.mulVec, dotProduct, nHat, Matrix.diagonal_apply, eVec, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single x]
    · by_cases hxm : x = m <;> simp [hxm]
    · intro y _ hy; simp [Ne.symm hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h1 : (nHat L * shiftMat L k.toInt).mulVec (eVec L m) r =
      (r.val : ℂ) * (if r = m + (k.toInt : ZMod L) then 1 else 0) := by
    rw [← Matrix.mulVec_mulVec, hn_shift]
  have h2 : (shiftMat L k.toInt * nHat L).mulVec (eVec L m) r =
      (m.val : ℂ) * (if r = m + (k.toInt : ZMod L) then 1 else 0) := by
    rw [← Matrix.mulVec_mulVec, hn_e, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hshift_e,
      mul_comm]
  rw [h1, h2, hshift_e]
  split_ifs with hr
  · subst hr; rw [hval_k]; ring
  · ring

namespace ZGradedDilation

variable {L : ℕ} {E : Type*} [NeZero L] [Fintype E] [DecidableEq E]

/-- Gauge-twisted dilation `D_ζ` obtained by phasing `φ_k ↦ ζ^k φ_k`. -/
def gaugeTwist (D : ZGradedDilation L E) (ζ : ℂ) (hζ : star ζ * ζ = 1) :
    ZGradedDilation L E where
  p := D.p
  φ := fun k => (ζ ^ k.toInt) • D.φ k
  hp_nonneg := D.hp_nonneg
  hp_pos_plus := D.hp_pos_plus
  hp_pos_minus := D.hp_pos_minus
  hp_sum := D.hp_sum
  hφ_norm := fun k => by
    rw [innerC_smul_left, innerC_smul_right, ← mul_assoc, star_zpow_mul_self hζ, one_mul,
      D.hφ_norm k]

theorem g2_gaugeTwist_krausOp (D : ZGradedDilation L E) (ζ : ℂ)
    (hζ_unit : star ζ * ζ = 1) (hζ_L : ζ ^ L = 1) (e : E) :
    (D.gaugeTwist ζ hζ_unit).krausOp e =
      gaugeOp L ζ * D.krausOp e * (gaugeOp L ζ)ᴴ := by
  simp only [krausOp, gaugeTwist, Pi.smul_apply, smul_eq_mul]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, g2_gauge_intertwining_shift L ζ hζ_unit hζ_L k.toInt,
    smul_smul]
  congr 1
  ring

theorem g2_gaugeTwist_channel_covariant (D : ZGradedDilation L E) (ζ : ℂ)
    (hζ_unit : star ζ * ζ = 1) (hζ_L : ζ ^ L = 1)
    (ρ : Matrix (ZMod L) (ZMod L) ℂ) :
    (D.gaugeTwist ζ hζ_unit).channel (gaugeOp L ζ * ρ * (gaugeOp L ζ)ᴴ) =
      gaugeOp L ζ * D.channel ρ * (gaugeOp L ζ)ᴴ := by
  have hZ := gaugeOp_unitary L ζ hζ_unit
  have hterm : ∀ Z K : Matrix (ZMod L) (ZMod L) ℂ, Zᴴ * Z = 1 →
      (Z * K * Zᴴ) * (Z * ρ * Zᴴ) * (Z * K * Zᴴ)ᴴ = Z * (K * ρ * Kᴴ) * Zᴴ := by
    intro Z K hZ1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (Z * K * Zᴴ) * (Z * ρ * Zᴴ) * (Z * (Kᴴ * Zᴴ))
        = Z * K * (Zᴴ * Z) * ρ * (Zᴴ * Z) * Kᴴ * Zᴴ := by simp only [Matrix.mul_assoc]
      _ = Z * K * 1 * ρ * 1 * Kᴴ * Zᴴ := by rw [hZ1]
      _ = Z * (K * ρ * Kᴴ) * Zᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  simp only [channel, g2_gaugeTwist_krausOp D ζ hζ_unit hζ_L]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  exact hterm (gaugeOp L ζ) (D.krausOp e) hZ.1

theorem g2_gaugeTwist_isometry_iff (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (ζ : ℂ) (hζ_unit : star ζ * ζ = 1) :
    ((D.gaugeTwist ζ hζ_unit).stinespringV)ᴴ * (D.gaugeTwist ζ hζ_unit).stinespringV = 1 ↔
      (D.stinespringV)ᴴ * D.stinespringV = 1 := by
  have hζ_ne : ζ ≠ 0 := by
    intro hz; rw [hz, mul_zero] at hζ_unit; exact zero_ne_one hζ_unit
  have hstar : star ζ = ζ⁻¹ := by
    calc star ζ = star ζ * (ζ * ζ⁻¹) := by rw [mul_inv_cancel₀ hζ_ne, mul_one]
      _ = (star ζ * ζ) * ζ⁻¹ := by ring
      _ = ζ⁻¹ := by rw [hζ_unit, one_mul]
  rw [(D.gaugeTwist ζ hζ_unit).theorem1_stinespring_isometry_iff_general hL,
    D.theorem1_stinespring_isometry_iff_general hL]
  have hov : ∀ j k : Branch, (D.gaugeTwist ζ hζ_unit).overlap j k =
      star (ζ ^ j.toInt) * (ζ ^ k.toInt) * D.overlap j k := by
    intro j k
    simp only [overlap, gaugeTwist]
    rw [innerC_smul_left, innerC_smul_right]
    ring
  have hmp : (D.gaugeTwist ζ hζ_unit).overlap .minus .plus = 0 ↔ D.overlap .minus .plus = 0 := by
    rw [hov .minus .plus]
    have hcoeff : star (ζ ^ Branch.minus.toInt) * (ζ ^ Branch.plus.toInt) ≠ 0 :=
      mul_ne_zero (star_ne_zero.mpr (zpow_ne_zero _ hζ_ne)) (zpow_ne_zero _ hζ_ne)
    simp [mul_eq_zero, hcoeff, hζ_ne]
  have hp0 : (D.gaugeTwist ζ hζ_unit).p .zero = D.p .zero := rfl
  have hpp : (D.gaugeTwist ζ hζ_unit).p .plus = D.p .plus := rfl
  have hpm : (D.gaugeTwist ζ hζ_unit).p .minus = D.p .minus := rfl
  have hp0_eq :
      (Real.sqrt (D.p .plus) : ℂ) * star ((D.gaugeTwist ζ hζ_unit).overlap .plus .zero) +
        (Real.sqrt (D.p .minus) : ℂ) * (D.gaugeTwist ζ hζ_unit).overlap .minus .zero =
      ζ * ((Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero) +
        (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero) := by
    rw [hov .plus .zero, hov .minus .zero]
    simp only [Branch.toInt_plus, Branch.toInt_zero, Branch.toInt_minus, zpow_one, zpow_zero,
      _root_.zpow_neg_one, star_mul, star_star, mul_one]
    rw [star_inv₀, hstar, inv_inv]
    ring
  rw [hp0, hpp, hpm, hp0_eq]
  have hz_ne : ζ ≠ 0 := hζ_ne
  simp [hmp, hz_ne, mul_left_comm]

theorem g2_gaugeTwist_gram_purity_invariant (D : ZGradedDilation L E)
    (ζ : ℂ) (hζ_unit : star ζ * ζ = 1) :
    ((D.gaugeTwist ζ hζ_unit).gramMat * (D.gaugeTwist ζ hζ_unit).gramMat).trace =
      (D.gramMat * D.gramMat).trace := by
  rw [(D.gaugeTwist ζ hζ_unit).gramMat_mul_gramMat_trace, D.gramMat_mul_gramMat_trace]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hov : ∀ a b : Branch, (D.gaugeTwist ζ hζ_unit).overlap a b =
      star (ζ ^ a.toInt) * (ζ ^ b.toInt) * D.overlap a b := by
    intro a b
    simp only [overlap, gaugeTwist]
    rw [innerC_smul_left, innerC_smul_right]
    ring
  rw [hov j k, hov k j]
  have h1 : star (ζ ^ j.toInt) * (ζ ^ j.toInt) = 1 := star_zpow_mul_self hζ_unit j.toInt
  have h2 : star (ζ ^ k.toInt) * (ζ ^ k.toInt) = 1 := star_zpow_mul_self hζ_unit k.toInt
  have hpj : (D.gaugeTwist ζ hζ_unit).p j = D.p j := rfl
  have hpk : (D.gaugeTwist ζ hζ_unit).p k = D.p k := rfl
  rw [hpj, hpk]
  calc (D.p j : ℂ) * (D.p k : ℂ) *
        (star (ζ ^ j.toInt) * ζ ^ k.toInt * D.overlap j k *
          (star (ζ ^ k.toInt) * ζ ^ j.toInt * D.overlap k j))
      = (D.p j : ℂ) * (D.p k : ℂ) *
          ((star (ζ ^ j.toInt) * ζ ^ j.toInt) * (star (ζ ^ k.toInt) * ζ ^ k.toInt) *
            (D.overlap j k * D.overlap k j)) := by ring
    _ = (D.p j : ℂ) * (D.p k : ℂ) * (D.overlap j k * D.overlap k j) := by rw [h1, h2]; ring

/-- **Shift-Group Translation Equivariance of `D.channel`:** -/
theorem g2_channel_shift_equivariant (D : ZGradedDilation L E) (m : ℤ)
    (ρ : Matrix (ZMod L) (ZMod L) ℂ) :
    shiftMat L m * D.channel ρ * (shiftMat L m)ᴴ =
      D.channel (shiftMat L m * ρ * (shiftMat L m)ᴴ) := by
  have hcomm : ∀ e : E, shiftMat L m * D.krausOp e = D.krausOp e * shiftMat L m := by
    intro e
    simp only [krausOp]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, shiftMat_mul, shiftMat_mul, add_comm]
  have hcomm_adj : ∀ e : E, (D.krausOp e)ᴴ * (shiftMat L m)ᴴ = (shiftMat L m)ᴴ * (D.krausOp e)ᴴ := by
    intro e
    have h := congrArg Matrix.conjTranspose (hcomm e)
    simpa [Matrix.conjTranspose_mul] using h
  simp only [channel]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  calc shiftMat L m * (D.krausOp e * ρ * (D.krausOp e)ᴴ) * (shiftMat L m)ᴴ
      = (shiftMat L m * D.krausOp e) * ρ * ((D.krausOp e)ᴴ * (shiftMat L m)ᴴ) := by
          simp only [Matrix.mul_assoc]
    _ = (D.krausOp e * shiftMat L m) * ρ * ((shiftMat L m)ᴴ * (D.krausOp e)ᴴ) := by
          rw [hcomm e, hcomm_adj e]
    _ = D.krausOp e * (shiftMat L m * ρ * (shiftMat L m)ᴴ) * (D.krausOp e)ᴴ := by
          simp only [Matrix.mul_assoc]

end ZGradedDilation

end G2GradingAndIntertwining

/-! ### 6. Corollary 1: Page-Wootters Conserved Clock Charge & Projector Invariance -/

section Corollary1PageWootters

/-- Page-Wootters conserved charge `Q_hat = c * μ - n - d + d_0`. -/
def pwCharge (c d₀ μ n d : ℤ) : ℤ := c * μ - n - d + d₀

theorem cor1_pwCharge_step_invariant (c d₀ μ n d k : ℤ) :
    pwCharge c d₀ (μ + 1) (n + k) (d + deltaD c k) = pwCharge c d₀ μ n d := by
  simp only [pwCharge, deltaD]
  ring

theorem cor1_pwCharge_path_conserved (c d₀ : ℤ) (m : ℕ) (ks : Fin m → ℤ) :
    pwCharge c d₀ (m : ℤ) (∑ t : Fin m, ks t) (d₀ + ∑ t : Fin m, deltaD c (ks t)) = 0 := by
  simp only [pwCharge, deltaD]
  have hsum : (∑ t : Fin m, (c - ks t)) = (m : ℤ) * c - ∑ t : Fin m, ks t := by
    simp [Finset.sum_sub_distrib, Finset.card_univ, Fintype.card_fin]
  rw [hsum]
  ring

theorem cor1_pwSetspace_specialization (μ n d : ℤ) :
    pwCharge 1 1 μ n d = μ - n - d + 1 := by
  simp [pwCharge]

/-- Composite Page-Wootters finite-ring state `(μ, n, d) ∈ ZMod L × ZMod L × ZMod L`. -/
abbrev PWState (L : ℕ) := ZMod L × ZMod L × ZMod L

/-- Orthogonal projector onto the conserved-charge subspace `Q_hat ≡ 0 (mod L)`. -/
def pwChargeProj (L : ℕ) (c d₀ : ℤ) : Matrix (PWState L) (PWState L) ℂ :=
  Matrix.diagonal (fun s : PWState L =>
    if (c : ZMod L) * s.1 - s.2.1 - s.2.2 + (d₀ : ZMod L) = 0 then 1 else 0)

/-- Branch shift operator on `(μ, n, d)`: `μ ↦ μ + 1`, `n ↦ n + k`, `d ↦ d + (c - k)`. -/
def pwBranchShift (L : ℕ) (c k : ℤ) : Matrix (PWState L) (PWState L) ℂ :=
  fun r s =>
    if r.1 = s.1 + 1 ∧ r.2.1 = s.2.1 + (k : ZMod L) ∧ r.2.2 = s.2.2 + ((c - k : ℤ) : ZMod L)
    then 1 else 0

lemma cor1_pwChargeProj_hermitian (L : ℕ) (c d₀ : ℤ) :
    (pwChargeProj L c d₀)ᴴ = pwChargeProj L c d₀ := by
  ext r s
  simp only [pwChargeProj, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

lemma cor1_pwChargeProj_idempotent (L : ℕ) [NeZero L] (c d₀ : ℤ) :
    pwChargeProj L c d₀ * pwChargeProj L c d₀ = pwChargeProj L c d₀ := by
  ext r s
  simp only [pwChargeProj, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single r]
  · by_cases hrs : r = s
    · subst hrs; split_ifs <;> simp
    · simp [hrs]
  · intro x _ hx; simp only [Ne.symm hx, ↓reduceIte, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cor1_pwBranchShift_conjTranspose (L : ℕ) (c k : ℤ) :
    (pwBranchShift L c k)ᴴ =
      fun r s : PWState L =>
        if s.1 = r.1 + 1 ∧ s.2.1 = r.2.1 + (k : ZMod L) ∧ s.2.2 = r.2.2 + ((c - k : ℤ) : ZMod L)
        then 1 else 0 := by
  ext r s
  simp only [Matrix.conjTranspose_apply, pwBranchShift]
  split_ifs <;> simp

lemma cor1_pwBranchShift_mul (L : ℕ) [NeZero L] (c j k : ℤ) :
    (pwBranchShift L c j)ᴴ * pwBranchShift L c k =
      fun r s : PWState L =>
        if r.1 = s.1 ∧ r.2.1 = s.2.1 + ((k - j : ℤ) : ZMod L) ∧
            r.2.2 = s.2.2 + ((j - k : ℤ) : ZMod L)
        then 1 else 0 := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [cor1_pwBranchShift_conjTranspose, pwBranchShift]
  let x₀ : PWState L := (s.1 + 1, s.2.1 + (k : ZMod L), s.2.2 + ((c - k : ℤ) : ZMod L))
  rw [Finset.sum_eq_single x₀]
  · have hx0 : x₀.1 = s.1 + 1 ∧ x₀.2.1 = s.2.1 + (k : ZMod L) ∧
        x₀.2.2 = s.2.2 + ((c - k : ℤ) : ZMod L) := ⟨rfl, rfl, rfl⟩
    rw [if_pos hx0, mul_one]
    dsimp only [x₀]
    have hiff :
        (s.1 + 1 = r.1 + 1 ∧ s.2.1 + (k : ZMod L) = r.2.1 + (j : ZMod L) ∧
          s.2.2 + ((c - k : ℤ) : ZMod L) = r.2.2 + ((c - j : ℤ) : ZMod L)) ↔
        (r.1 = s.1 ∧ r.2.1 = s.2.1 + ((k - j : ℤ) : ZMod L) ∧
          r.2.2 = s.2.2 + ((j - k : ℤ) : ZMod L)) := by
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨?_, ?_, ?_⟩
        · exact (add_right_cancel h1).symm
        · have h2' : r.2.1 = s.2.1 + (k : ZMod L) - (j : ZMod L) := eq_sub_of_add_eq h2.symm
          rw [h2']; push_cast; ring
        · have h3' : r.2.2 = s.2.2 + ((c - k : ℤ) : ZMod L) - ((c - j : ℤ) : ZMod L) :=
            eq_sub_of_add_eq h3.symm
          rw [h3']; push_cast; ring
      · rintro ⟨h1, h2, h3⟩
        refine ⟨by rw [h1], ?_, ?_⟩
        · rw [h2]; push_cast; ring
        · rw [h3]; push_cast; ring
    split_ifs with ha hb hb
    · rfl
    · exact absurd (hiff.mp ha) hb
    · exact absurd (hiff.mpr hb) ha
    · rfl
  · intro x _ hx
    have hnot : ¬ (x.1 = s.1 + 1 ∧ x.2.1 = s.2.1 + (k : ZMod L) ∧
        x.2.2 = s.2.2 + ((c - k : ℤ) : ZMod L)) := by
      intro h; apply hx; exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
    rw [if_neg hnot, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma cor1_pwBranchShift_unitary (L : ℕ) [NeZero L] (c k : ℤ) :
    (pwBranchShift L c k)ᴴ * pwBranchShift L c k = 1 := by
  rw [cor1_pwBranchShift_mul]
  ext r s
  simp only [sub_self, Int.cast_zero, add_zero, Matrix.one_apply]
  have hiff : (r.1 = s.1 ∧ r.2.1 = s.2.1 ∧ r.2.2 = s.2.2) ↔ r = s := by
    constructor
    · rintro ⟨h1, h2, h3⟩; ext <;> assumption
    · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (hiff.mp h1) h2
  · exact absurd (hiff.mpr h2) h1
  · rfl

theorem cor1_pwBranchShift_commutes_proj (L : ℕ) [NeZero L] (c d₀ k : ℤ) :
    pwBranchShift L c k * pwChargeProj L c d₀ = pwChargeProj L c d₀ * pwBranchShift L c k := by
  ext r s
  simp only [Matrix.mul_apply, pwBranchShift, pwChargeProj, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single s, Finset.sum_eq_single r]
  · simp only [↓reduceIte]
    by_cases hstep : r.1 = s.1 + 1 ∧ r.2.1 = s.2.1 + (k : ZMod L) ∧
        r.2.2 = s.2.2 + ((c - k : ℤ) : ZMod L)
    · have hcharge :
          (c : ZMod L) * r.1 - r.2.1 - r.2.2 + (d₀ : ZMod L) =
          (c : ZMod L) * s.1 - s.2.1 - s.2.2 + (d₀ : ZMod L) := by
        rw [hstep.1, hstep.2.1, hstep.2.2]; push_cast; ring
      rw [if_pos hstep, hcharge, mul_comm]
    · rw [if_neg hstep, zero_mul, mul_zero]
  · intro x _ hx; simp [Ne.symm hx]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

namespace ZGradedDilation

variable {L : ℕ} {E : Type*} [NeZero L] [Fintype E] [DecidableEq E]

/-- Page-Wootters composite Kraus operator on `(μ, n, d)`. -/
def pwKrausOp (D : ZGradedDilation L E) (c : ℤ) (e : E) :
    Matrix (PWState L) (PWState L) ℂ :=
  ∑ k : Branch, ((Real.sqrt (D.p k) : ℂ) * D.φ k e) • pwBranchShift L c k.toInt

/-- Page-Wootters composite channel on `(μ, n, d)`. -/
def pwChannel (D : ZGradedDilation L E) (c : ℤ)
    (ρ : Matrix (PWState L) (PWState L) ℂ) : Matrix (PWState L) (PWState L) ℂ :=
  ∑ e : E, D.pwKrausOp c e * ρ * (D.pwKrausOp c e)ᴴ

lemma cor1_pwKrausOp_commutes_proj (D : ZGradedDilation L E) (c d₀ : ℤ) (e : E) :
    D.pwKrausOp c e * pwChargeProj L c d₀ = pwChargeProj L c d₀ * D.pwKrausOp c e := by
  simp only [pwKrausOp]
  rw [Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, cor1_pwBranchShift_commutes_proj]

/-- **Corollary 1 (Page-Wootters CPTP Completeness under `Vᴴ V = 1`, `L ≥ 5`):** -/
theorem cor1_pwChannel_cptp (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (h_iso : (D.stinespringV)ᴴ * D.stinespringV = 1) (c : ℤ) :
    (∑ e : E, (D.pwKrausOp c e)ᴴ * D.pwKrausOp c e) = 1 := by
  have hiso_cond := (D.theorem1_stinespring_isometry_iff_general hL).mp h_iso
  have hm_mp : D.overlap .minus .plus = 0 := hiso_cond.1
  have hm_pm : D.overlap .plus .minus = 0 := by
    rw [← D.overlap_conj_symm, hm_mp, star_zero]
  have hsum_expand : (∑ e : E, (D.pwKrausOp c e)ᴴ * D.pwKrausOp c e) =
      ∑ j : Branch, ∑ k : Branch,
        ((Real.sqrt (D.p j) : ℂ) * (Real.sqrt (D.p k) : ℂ) * D.overlap j k) •
          ((pwBranchShift L c j.toInt)ᴴ * pwBranchShift L c k.toInt) := by
    have hterm : ∀ e : E, (D.pwKrausOp c e)ᴴ * D.pwKrausOp c e =
        ∑ j : Branch, ∑ k : Branch,
          ((Real.sqrt (D.p j) : ℂ) * (Real.sqrt (D.p k) : ℂ) * (star (D.φ j e) * D.φ k e)) •
            ((pwBranchShift L c j.toInt)ᴴ * pwBranchShift L c k.toInt) := by
      intro e
      simp only [pwKrausOp, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [overlap, innerC, Finset.mul_sum]
  rw [hsum_expand]
  simp only [Branch.sum_univ, Branch.toInt_plus, Branch.toInt_zero, Branch.toInt_minus,
    cor1_pwBranchShift_unitary, D.overlap_self, hm_mp, hm_pm, mul_zero, zero_smul]
  have h_sqrt_sq : ∀ k, (Real.sqrt (D.p k) : ℂ) * (Real.sqrt (D.p k) : ℂ) = (D.p k : ℂ) := by
    intro k; exact_mod_cast Real.mul_self_sqrt (D.hp_nonneg k)
  have h_sum_p : (D.p .plus : ℂ) + (D.p .zero : ℂ) + (D.p .minus : ℂ) = 1 := by
    exact_mod_cast D.hp_sum
  have h0p : D.overlap .zero .plus = star (D.overlap .plus .zero) := by rw [D.overlap_conj_symm]
  have h0m : D.overlap .zero .minus = star (D.overlap .minus .zero) := by rw [D.overlap_conj_symm]
  have hc1_zero : (Real.sqrt (D.p .zero) : ℂ) *
      ((Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero) +
        (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero) = 0 := hiso_cond.2
  have hc1_star_zero : (Real.sqrt (D.p .zero) : ℂ) *
      ((Real.sqrt (D.p .plus) : ℂ) * D.overlap .plus .zero +
        (Real.sqrt (D.p .minus) : ℂ) * star (D.overlap .minus .zero)) = 0 := by
    have hs := congrArg star hc1_zero
    simp only [star_mul, star_add, star_zero, star_star] at hs
    have hre : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by simp [Complex.star_def]
    simp only [hre] at hs
    calc (Real.sqrt (D.p .zero) : ℂ) *
          ((Real.sqrt (D.p .plus) : ℂ) * D.overlap .plus .zero +
            (Real.sqrt (D.p .minus) : ℂ) * star (D.overlap .minus .zero))
        = (D.overlap .plus .zero * (Real.sqrt (D.p .plus) : ℂ) +
            star (D.overlap .minus .zero) * (Real.sqrt (D.p .minus) : ℂ)) *
            (Real.sqrt (D.p .zero) : ℂ) := by ring
      _ = 0 := hs
  have hp_m1 : (pwBranchShift L c 0)ᴴ * pwBranchShift L c 1 =
      (pwBranchShift L c (-1))ᴴ * pwBranchShift L c 0 := by
    rw [cor1_pwBranchShift_mul, cor1_pwBranchShift_mul]
    norm_num
    rfl
  have hp_p1 : (pwBranchShift L c 1)ᴴ * pwBranchShift L c 0 =
      (pwBranchShift L c 0)ᴴ * pwBranchShift L c (-1) := by
    rw [cor1_pwBranchShift_mul, cor1_pwBranchShift_mul]
    norm_num
    rfl
  have hc1_p :
      ((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * D.overlap .zero .plus) •
          ((pwBranchShift L c 0)ᴴ * pwBranchShift L c 1) +
        ((Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .minus .zero) •
          ((pwBranchShift L c (-1))ᴴ * pwBranchShift L c 0) = 0 := by
    rw [hp_m1, h0p, ← add_smul]
    have hcoeff :
        (Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero) +
          (Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .minus .zero = 0 := by
      calc _ = (Real.sqrt (D.p .zero) : ℂ) *
              ((Real.sqrt (D.p .plus) : ℂ) * star (D.overlap .plus .zero) +
                (Real.sqrt (D.p .minus) : ℂ) * D.overlap .minus .zero) := by ring
        _ = 0 := hc1_zero
    rw [hcoeff, zero_smul]
  have hc1_m :
      ((Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .plus .zero) •
          ((pwBranchShift L c 1)ᴴ * pwBranchShift L c 0) +
        ((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * D.overlap .zero .minus) •
          ((pwBranchShift L c 0)ᴴ * pwBranchShift L c (-1)) = 0 := by
    rw [hp_p1, h0m, ← add_smul]
    have hcoeff :
        (Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .plus .zero +
          (Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * star (D.overlap .minus .zero) = 0 := by
      calc _ = (Real.sqrt (D.p .zero) : ℂ) *
              ((Real.sqrt (D.p .plus) : ℂ) * D.overlap .plus .zero +
                (Real.sqrt (D.p .minus) : ℂ) * star (D.overlap .minus .zero)) := by ring
        _ = 0 := hc1_star_zero
    rw [hcoeff, zero_smul]
  calc (((Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * 1) • (1 : Matrix (PWState L) (PWState L) ℂ) +
          ((Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .plus .zero) •
            ((pwBranchShift L c 1)ᴴ * pwBranchShift L c 0) + 0) +
        (((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * D.overlap .zero .plus) •
            ((pwBranchShift L c 0)ᴴ * pwBranchShift L c 1) +
          ((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * 1) • (1 : Matrix (PWState L) (PWState L) ℂ) +
          ((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * D.overlap .zero .minus) •
            ((pwBranchShift L c 0)ᴴ * pwBranchShift L c (-1))) +
        (0 +
          ((Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .minus .zero) •
            ((pwBranchShift L c (-1))ᴴ * pwBranchShift L c 0) +
          ((Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * 1) • (1 : Matrix (PWState L) (PWState L) ℂ))
      = (((D.p .plus : ℂ) + (D.p .zero : ℂ) + (D.p .minus : ℂ)) • (1 : Matrix (PWState L) (PWState L) ℂ)) +
          (((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .plus) : ℂ) * D.overlap .zero .plus) •
              ((pwBranchShift L c 0)ᴴ * pwBranchShift L c 1) +
            ((Real.sqrt (D.p .minus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .minus .zero) •
              ((pwBranchShift L c (-1))ᴴ * pwBranchShift L c 0)) +
          (((Real.sqrt (D.p .plus) : ℂ) * (Real.sqrt (D.p .zero) : ℂ) * D.overlap .plus .zero) •
              ((pwBranchShift L c 1)ᴴ * pwBranchShift L c 0) +
            ((Real.sqrt (D.p .zero) : ℂ) * (Real.sqrt (D.p .minus) : ℂ) * D.overlap .zero .minus) •
              ((pwBranchShift L c 0)ᴴ * pwBranchShift L c (-1))) := by
          simp only [mul_one, h_sqrt_sq, add_smul]; abel
    _ = 1 := by rw [h_sum_p, one_smul, hc1_p, hc1_m, add_zero, add_zero]

/-- **Corollary 1 (Exact Projector Invariance under Page-Wootters Evolution):** -/
theorem cor1_pwChannel_preserves_charge_proj (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (h_iso : (D.stinespringV)ᴴ * D.stinespringV = 1) (c d₀ : ℤ)
    (ρ : Matrix (PWState L) (PWState L) ℂ) :
    D.pwChannel c (pwChargeProj L c d₀ * ρ * pwChargeProj L c d₀) =
      pwChargeProj L c d₀ * D.pwChannel c ρ * pwChargeProj L c d₀ ∧
    (pwChargeProj L c d₀ * D.pwChannel c ρ).trace = (pwChargeProj L c d₀ * ρ).trace := by
  let P := pwChargeProj L c d₀
  have hP_herm : Pᴴ = P := cor1_pwChargeProj_hermitian L c d₀
  have hcomm : ∀ e : E, D.pwKrausOp c e * P = P * D.pwKrausOp c e :=
    D.cor1_pwKrausOp_commutes_proj c d₀
  have hcomm_adj : ∀ e : E, (D.pwKrausOp c e)ᴴ * P = P * (D.pwKrausOp c e)ᴴ := by
    intro e
    have h := congrArg Matrix.conjTranspose (hcomm e)
    simpa [Matrix.conjTranspose_mul, hP_herm] using h.symm
  constructor
  · simp only [pwChannel]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    calc D.pwKrausOp c e * (P * ρ * P) * (D.pwKrausOp c e)ᴴ
        = (D.pwKrausOp c e * P) * ρ * (P * (D.pwKrausOp c e)ᴴ) := by
            simp only [Matrix.mul_assoc]
      _ = (P * D.pwKrausOp c e) * ρ * ((D.pwKrausOp c e)ᴴ * P) := by
            rw [hcomm e, hcomm_adj e]
      _ = P * (D.pwKrausOp c e * ρ * (D.pwKrausOp c e)ᴴ) * P := by
            simp only [Matrix.mul_assoc]
  · have hcptp := D.cor1_pwChannel_cptp hL h_iso c
    calc (P * D.pwChannel c ρ).trace
        = (∑ e : E, P * (D.pwKrausOp c e * ρ * (D.pwKrausOp c e)ᴴ)).trace := by
            simp only [pwChannel, Matrix.mul_sum]
      _ = ∑ e : E, (P * D.pwKrausOp c e * ρ * (D.pwKrausOp c e)ᴴ).trace := by
            rw [Matrix.trace_sum]; simp only [Matrix.mul_assoc]
      _ = ∑ e : E, ((D.pwKrausOp c e * P) * ρ * (D.pwKrausOp c e)ᴴ).trace := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [hcomm e]
      _ = ∑ e : E, ((D.pwKrausOp c e)ᴴ * D.pwKrausOp c e * (P * ρ)).trace := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = ((∑ e : E, (D.pwKrausOp c e)ᴴ * D.pwKrausOp c e) * (P * ρ)).trace := by
            rw [← Matrix.trace_sum, ← Finset.sum_mul]
      _ = (P * ρ).trace := by rw [hcptp, Matrix.one_mul]

end ZGradedDilation

end Corollary1PageWootters

/-! ### 7. Corollary 2: Boundary Crooks Fluctuation Relation & Petz-Dual Reciprocity -/

section Corollary2BoundaryCrooks

/-- Symmetric Glauber thermal factor `w(E_a, E_b) = 1 / (1 + exp(β (E_b - E_a)))`. -/
def glauberSym (β Ea Eb : ℝ) : ℝ :=
  1 / (1 + Real.exp (β * (Eb - Ea)))

/-- Constitutive forward step transition weight `P(n → n + k) = α b^(c - k) w(E_a, E_b)`. -/
def crooksStepFwd (α b β : ℝ) (c k : ℤ) (Ea Eb : ℝ) : ℝ :=
  α * omegaVol b c k * glauberSym β Ea Eb

/-- Constitutive reverse step transition weight `P(n + k → n) = α b^(c + k) w(E_b, E_a)`. -/
def crooksStepRev (α b β : ℝ) (c k : ℤ) (Ea Eb : ℝ) : ℝ :=
  α * omegaVol b c (-k) * glauberSym β Eb Ea

theorem cor2_glauber_ratio (β Ea Eb : ℝ) :
    glauberSym β Ea Eb / glauberSym β Eb Ea = Real.exp (β * (Ea - Eb)) := by
  simp only [glauberSym]
  have h1 : 0 < 1 + Real.exp (β * (Eb - Ea)) := by positivity
  have h2 : 0 < 1 + Real.exp (β * (Ea - Eb)) := by positivity
  have hexp : Real.exp (β * (Eb - Ea)) = (Real.exp (β * (Ea - Eb)))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hexp]
  have hpos : 0 < Real.exp (β * (Ea - Eb)) := Real.exp_pos _
  field_simp [h1.ne', h2.ne', hpos.ne']
  ring

/-- **Corollary 2a (Single-Step Boundary Crooks Log-Ratio):**
    `log (P_fwd / P_rev) = β (E_a - E_b) - 2 (log b) k`. -/
theorem cor2_crooks_step_log_ratio {α b : ℝ} (hα : 0 < α) (hb : 0 < b)
    (β : ℝ) (c k : ℤ) (Ea Eb : ℝ) :
    Real.log (crooksStepFwd α b β c k Ea Eb / crooksStepRev α b β c k Ea Eb) =
      β * (Ea - Eb) - 2 * Real.log b * (k : ℝ) := by
  have hOm_rev : omegaVol b c (-k) ≠ 0 := (g2_omegaVol_pos hb c (-k)).ne'
  have hg_rev : glauberSym β Eb Ea ≠ 0 := by
    simp only [glauberSym]; positivity
  have hratio : crooksStepFwd α b β c k Ea Eb / crooksStepRev α b β c k Ea Eb =
      b ^ (-2 * k) * Real.exp (β * (Ea - Eb)) := by
    simp only [crooksStepFwd, crooksStepRev]
    calc (α * omegaVol b c k * glauberSym β Ea Eb) /
          (α * omegaVol b c (-k) * glauberSym β Eb Ea)
        = (omegaVol b c k / omegaVol b c (-k)) * (glauberSym β Ea Eb / glauberSym β Eb Ea) := by
            field_simp [hα.ne', hOm_rev, hg_rev]
      _ = b ^ (-2 * k) * Real.exp (β * (Ea - Eb)) := by
            rw [g2_omegaVol_ratio hb.ne' c k, cor2_glauber_ratio]
  rw [hratio, Real.log_mul (zpow_pos hb (-2 * k)).ne' (Real.exp_pos _).ne',
    Real.log_zpow, Real.log_exp]
  push_cast
  ring

/-- **Corollary 2b (Path-Independent Boundary Crooks Telescoping Theorem):** -/
theorem cor2_boundary_crooks_telescoping {α b : ℝ} (hα : 0 < α) (hb : 0 < b)
    (β : ℝ) (c : ℤ) (m : ℕ) (n : Fin (m + 1) → ℤ) (E_val : Fin (m + 1) → ℝ) :
    (∑ t : Fin m,
      Real.log (crooksStepFwd α b β c (n t.succ - n t.castSucc) (E_val t.castSucc) (E_val t.succ) /
        crooksStepRev α b β c (n t.succ - n t.castSucc) (E_val t.castSucc) (E_val t.succ))) =
      β * (E_val 0 - E_val ⟨m, Nat.lt_succ_self m⟩) -
        2 * Real.log b * ((n ⟨m, Nat.lt_succ_self m⟩ - n 0 : ℤ) : ℝ) := by
  have hterm : ∀ t : Fin m,
      Real.log (crooksStepFwd α b β c (n t.succ - n t.castSucc) (E_val t.castSucc) (E_val t.succ) /
        crooksStepRev α b β c (n t.succ - n t.castSucc) (E_val t.castSucc) (E_val t.succ)) =
      (β * E_val t.castSucc + 2 * Real.log b * (n t.castSucc : ℝ)) -
        (β * E_val t.succ + 2 * Real.log b * (n t.succ : ℝ)) := by
    intro t
    rw [cor2_crooks_step_log_ratio hα hb]
    push_cast
    ring
  simp_rw [hterm]
  have htel : ∀ (k : ℕ) (f : Fin (k + 1) → ℝ),
      (∑ t : Fin k, (f t.castSucc - f t.succ)) = f 0 - f ⟨k, Nat.lt_succ_self k⟩ := by
    intro k
    induction k with
    | zero => intro f; simp
    | succ k ih =>
      intro f
      rw [Fin.sum_univ_castSucc]
      have ih' := ih (fun i => f i.castSucc)
      have hsub_eq : (∑ t : Fin k, (f t.castSucc.castSucc - f t.succ.castSucc)) =
          f 0 - f ⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ := ih'
      have hlast : (Fin.last k).castSucc = (⟨k, Nat.lt_succ_of_lt (Nat.lt_succ_self k)⟩ : Fin (k + 2)) := rfl
      have hlast_succ : (Fin.last k).succ = (⟨k + 1, Nat.lt_succ_self (k + 1)⟩ : Fin (k + 2)) := rfl
      change (∑ t : Fin k, (f t.castSucc.castSucc - f t.succ.castSucc)) +
          (f (Fin.last k).castSucc - f (Fin.last k).succ) =
        f 0 - f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
      rw [hsub_eq, hlast, hlast_succ]
      ring
  rw [htel m (fun i : Fin (m + 1) => β * E_val i + 2 * Real.log b * (n i : ℝ))]
  push_cast
  ring

theorem cor2_setspace_boundary_crooks (ΔN_CS : ℝ) :
    -2 * Real.log 2 * (2 * ΔN_CS) = -4 * Real.log 2 * ΔN_CS := by
  ring

/-- **Corollary 2c (Exact Integral Fluctuation Theorem `⟨e^(-Σ)⟩ = 1`):** -/
theorem cor2_integral_fluctuation_theorem {Γ : Type*} [Fintype Γ]
    (PF PR : Γ → ℝ) (hPF : ∀ γ, 0 < PF γ) (hPR : ∀ γ, 0 < PR γ)
    (hPR_sum : ∑ γ : Γ, PR γ = 1) :
    (∑ γ : Γ, PF γ * Real.exp (-Real.log (PF γ / PR γ))) = 1 := by
  have hterm : ∀ γ : Γ, PF γ * Real.exp (-Real.log (PF γ / PR γ)) = PR γ := by
    intro γ
    have hdiv : 0 < PF γ / PR γ := div_pos (hPF γ) (hPR γ)
    rw [Real.exp_neg, Real.exp_log hdiv]
    field_simp [(hPF γ).ne', (hPR γ).ne']
  simp_rw [hterm, hPR_sum]

namespace ZGradedDilation

variable {L : ℕ} {E : Type*} [NeZero L] [Fintype E] [DecidableEq E]

/-- **Corollary 2d (Exact Site-to-Site Transition Probability `⟨n+k | E(|n⟩⟨n|) | n+k⟩ = p_k`):** -/
theorem cor2_channel_site_transition_prob (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (n : ZMod L) (k : Branch) :
    (D.channel (siteProj L n)) (n + (k.toInt : ZMod L)) (n + (k.toInt : ZMod L)) =
      (D.p k : ℂ) := by
  have h_expand : D.channel (siteProj L n) =
      ∑ j : Branch, ∑ l : Branch,
        ((Real.sqrt (D.p j) : ℂ) * (Real.sqrt (D.p l) : ℂ) * D.overlap l j) •
          (shiftMat L j.toInt * siteProj L n * (shiftMat L l.toInt)ᴴ) := by
    have hK : ∀ e : E, D.krausOp e * siteProj L n * (D.krausOp e)ᴴ =
        ∑ j : Branch, ∑ l : Branch,
          ((Real.sqrt (D.p j) : ℂ) * (Real.sqrt (D.p l) : ℂ) * (star (D.φ l e) * D.φ j e)) •
            (shiftMat L j.toInt * siteProj L n * (shiftMat L l.toInt)ᴴ) := by
      intro e
      simp only [krausOp, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
      rw [Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      congr 1
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    simp only [channel]
    simp_rw [hK]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [overlap, innerC, Finset.mul_sum]
  have hshift_proj : ∀ j l : Branch,
      (shiftMat L j.toInt * siteProj L n * (shiftMat L l.toInt)ᴴ)
        (n + (k.toInt : ZMod L)) (n + (k.toInt : ZMod L)) =
      if j = k ∧ l = k then 1 else 0 := by
    intro j l
    have hentry : ∀ x : ZMod L, (shiftMat L j.toInt * siteProj L n * (shiftMat L l.toInt)ᴴ) x x =
        if x = n + (j.toInt : ZMod L) ∧ x = n + (l.toInt : ZMod L) then 1 else 0 := by
      intro x
      simp only [Matrix.mul_apply, shiftMat, siteProj, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single n]
      · rw [Finset.sum_eq_single n]
        · simp only [and_self, ↓reduceIte, mul_one, one_mul]
          by_cases h1 : x = n + (j.toInt : ZMod L)
          · by_cases h2 : x = n + (l.toInt : ZMod L)
            · simp [h1, h2]
            · simp [h1, h2]
          · simp [h1]
        · intro y _ hy; simp [hy]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro z _ hz
        have h0 : (∑ y : ZMod L, (if x = y + (j.toInt : ZMod L) then (1 : ℂ) else 0) *
            if y = n ∧ z = n then 1 else 0) = 0 := by
          refine Finset.sum_eq_zero fun y _ => ?_; simp [hz]
        rw [h0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hentry]
    have hcast : ∀ a : Branch, n + (k.toInt : ZMod L) = n + (a.toInt : ZMod L) ↔ a = k := by
      intro a
      constructor
      · intro ha
        have hmod : (k.toInt : ZMod L) = (a.toInt : ZMod L) := add_left_cancel ha
        have hk_b : -2 ≤ k.toInt ∧ k.toInt ≤ 2 := by cases k <;> simp
        have ha_b : -2 ≤ a.toInt ∧ a.toInt ≤ 2 := by cases a <;> simp
        have heq : k.toInt = a.toInt := (zmod_cast_eq_iff_of_five_le hL hk_b ha_b).mp hmod
        cases k <;> cases a <;> simp at heq ⊢ <;> contradiction
      · intro ha; rw [ha]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; exact ⟨(hcast j).mp h1.1, (hcast l).mp h1.2⟩
    · exfalso; apply h1; exact ⟨(hcast j).mpr h2.1, (hcast l).mpr h2.2⟩
    · rfl
  rw [h_expand]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hshift_proj]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp only [and_self, ↓reduceIte, mul_one, D.overlap_self]
      exact_mod_cast Real.mul_self_sqrt (D.hp_nonneg k)
    · intro l _ hl; simp [hl]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    refine Finset.sum_eq_zero fun l _ => ?_; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Corollary 2e (Petz-Dual Transition Reciprocity):**
    `⟨n | R_{I/L}(|n+k⟩⟨n+k|) | n⟩ = ⟨n+k | E(|n⟩⟨n|) | n+k⟩`. -/
theorem cor2_petz_dual_transition_reciprocity (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (n : ZMod L) (k : Branch) :
    (D.dualChannel (siteProj L (n + (k.toInt : ZMod L)))) n n =
      (D.channel (siteProj L n)) (n + (k.toInt : ZMod L)) (n + (k.toInt : ZMod L)) := by
  have h1 : (D.dualChannel (siteProj L (n + (k.toInt : ZMod L)))) n n =
      (siteProj L n * D.dualChannel (siteProj L (n + (k.toInt : ZMod L)))).trace :=
    (trace_siteProj_mul L n _).symm
  have h2 : (D.channel (siteProj L n)) (n + (k.toInt : ZMod L)) (n + (k.toInt : ZMod L)) =
      (siteProj L (n + (k.toInt : ZMod L)) * D.channel (siteProj L n)).trace :=
    (trace_siteProj_mul L (n + (k.toInt : ZMod L)) _).symm
  rw [h1, h2]
  simp only [dualChannel, channel, Matrix.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  calc (siteProj L n * ((D.krausOp e)ᴴ * siteProj L (n + (k.toInt : ZMod L)) * D.krausOp e)).trace
      = ((siteProj L n * (D.krausOp e)ᴴ) * (siteProj L (n + (k.toInt : ZMod L)) * D.krausOp e)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((siteProj L (n + (k.toInt : ZMod L)) * D.krausOp e) * (siteProj L n * (D.krausOp e)ᴴ)).trace :=
          Matrix.trace_mul_comm _ _
    _ = (siteProj L (n + (k.toInt : ZMod L)) * (D.krausOp e * siteProj L n * (D.krausOp e)ᴴ)).trace := by
          simp only [Matrix.mul_assoc]

/-- **Corollary 2f (Quantum Detailed-Balance Log-Ratio under Microcanonical Weights):** -/
theorem cor2_petz_detailed_balance_log_ratio (D : ZGradedDilation L E) (hL : 5 ≤ L)
    (n : ZMod L) {α b : ℝ} (hα : 0 < α) (hb : 0 < b) (c : ℤ)
    (hp_plus : D.p .plus = α * omegaVol b c 1)
    (hp_minus : D.p .minus = α * omegaVol b c (-1)) :
    Real.log (((D.channel (siteProj L n)) (n + 1) (n + 1)).re /
      ((D.channel (siteProj L (n + 1))) n n).re) = -2 * Real.log b := by
  have hf := D.cor2_channel_site_transition_prob hL n .plus
  have hr := D.cor2_channel_site_transition_prob hL (n + 1) .minus
  have hn_eq : (n + 1) + (Branch.minus.toInt : ZMod L) = n := by
    simp only [Branch.toInt_minus, Int.cast_neg, Int.cast_one]; ring
  have hp_eq : n + (Branch.plus.toInt : ZMod L) = n + 1 := by
    simp only [Branch.toInt_plus, Int.cast_one]
  rw [hp_eq] at hf
  rw [hn_eq] at hr
  rw [hf, hr]
  simp only [Complex.ofReal_re, hp_plus, hp_minus]
  have hOm_m : omegaVol b c (-1) ≠ 0 := (g2_omegaVol_pos hb c (-1)).ne'
  have hdiv : (α * omegaVol b c 1) / (α * omegaVol b c (-1)) = b ^ (-2 : ℤ) := by
    calc (α * omegaVol b c 1) / (α * omegaVol b c (-1))
        = omegaVol b c 1 / omegaVol b c (-1) := by field_simp [hα.ne', hOm_m]
      _ = b ^ (-2 * (1 : ℤ)) := g2_omegaVol_ratio hb.ne' c 1
      _ = b ^ (-2 : ℤ) := by norm_num
  rw [hdiv, Real.log_zpow]
  norm_num

end ZGradedDilation

end Corollary2BoundaryCrooks

/-! ### 8. Corollary 3 Regime B: 2D Decoherence-Free Subspace (DFS) -/

section Corollary3RegimeBDFS

/-- Regime B `γ = 1` dilation over `Fin 3` ancilla with `p_+ = p_- = p`, `p_0 = 1 - 2p`, phase `φ`. -/
def regimeBDilation (L : ℕ) (p φ : ℝ) (hp : 0 < p) (h2p : 2 * p ≤ 1) :
    ZGradedDilation L (Fin 3) where
  p := fun k => match k with
    | .plus => p
    | .zero => 1 - 2 * p
    | .minus => p
  φ := fun k => match k with
    | .plus => ![1, 0, 0]
    | .zero =>
        ![((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * φ),
          -((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * φ),
          0]
    | .minus => ![0, 1, 0]
  hp_nonneg := fun k => by cases k <;> dsimp <;> linarith
  hp_pos_plus := hp
  hp_pos_minus := hp
  hp_sum := by dsimp; ring
  hφ_norm := fun k => by
    cases k
    · simp [innerC, Fin.sum_univ_three]
    · simp only [innerC, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hsq : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
          calc (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ)
              = 1 / (Real.sqrt 2 * Real.sqrt 2) := by ring
            _ = 1 / 2 := by rw [h2]
        rw [← Complex.ofReal_mul, hr]
        norm_num
      have hexp1 : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [← Complex.exp_add]
        simp [Complex.exp_zero]
      have hexp2 : star (Complex.exp (-Complex.I * (φ : ℂ))) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
        rw [Complex.star_def, ← Complex.exp_conj]
        simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [← Complex.exp_add]
        simp [Complex.exp_zero]
      have hstar_r : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        simp [Complex.star_def]
      simp only [star_neg, star_mul, hstar_r, star_zero, zero_mul, add_zero, neg_mul, mul_neg, neg_neg]
      rw [show -(Complex.I * (φ : ℂ)) = -Complex.I * ↑φ by ring]
      calc star (Complex.exp (Complex.I * ↑φ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ↑φ)) +
            star (Complex.exp (-Complex.I * ↑φ)) * ((1 / Real.sqrt 2 : ℝ) : ℂ) *
              (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ↑φ))
          = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (star (Complex.exp (Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑φ)) +
            (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (star (Complex.exp (-Complex.I * ↑φ)) * Complex.exp (-Complex.I * ↑φ)) := by ring
        _ = (1 / 2 : ℂ) * 1 + (1 / 2 : ℂ) * 1 := by rw [hsq, hexp1, hexp2]
        _ = 1 := by norm_num
    · simp [innerC, Fin.sum_univ_three]

theorem regimeBDilation_isometry (L : ℕ) [NeZero L] (hL : 5 ≤ L) (p φ : ℝ)
    (hp : 0 < p) (h2p : 2 * p ≤ 1) :
    ((regimeBDilation L p φ hp h2p).stinespringV)ᴴ *
      (regimeBDilation L p φ hp h2p).stinespringV = 1 := by
  rw [(regimeBDilation L p φ hp h2p).theorem1_stinespring_isometry_iff_general hL]
  constructor
  · simp [ZGradedDilation.overlap, regimeBDilation, innerC, Fin.sum_univ_three]
  · have h1 : (regimeBDilation L p φ hp h2p).overlap .plus .zero =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ↑φ) := by
      simp [ZGradedDilation.overlap, regimeBDilation, innerC, Fin.sum_univ_three]
    have h2 : (regimeBDilation L p φ hp h2p).overlap .minus .zero =
        -((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ↑φ) := by
      simp [ZGradedDilation.overlap, regimeBDilation, innerC, Fin.sum_univ_three]
    have hstar_r : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      simp [Complex.star_def]
    have hexp_conj : star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [h1, h2]
    simp only [regimeBDilation, star_mul, hstar_r, hexp_conj]
    ring

/-- Normalized Bloch momentum vector `|θ_m⟩` on `ZMod L`, `θ_m = 2π m / L`. -/
def blochVec (L : ℕ) [NeZero L] (m : ℤ) : ZMod L → ℂ :=
  fun n => (1 / (Real.sqrt L : ℂ)) *
    Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (n.val : ℂ))

private lemma zmod_exp_period (L : ℕ) [NeZero L] (m : ℤ) (a b : ℤ)
    (hab : (a : ZMod L) = (b : ZMod L)) :
    Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (a : ℂ)) =
      Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (b : ℂ)) := by
  have hdvd : (L : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub a b L).mp hab
  rcases hdvd with ⟨q, hq⟩
  have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hdiff : Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (b : ℂ) =
      Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (a : ℂ) +
        ((m * q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    have hba : (b : ℂ) = (a : ℂ) + (L : ℂ) * (q : ℂ) := by exact_mod_cast (by linarith : b = a + L * q)
    rw [hba]
    push_cast
    field_simp [hL_ne]
  rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma blochVec_norm (L : ℕ) [NeZero L] (m : ℤ) :
    innerC (blochVec L m) (blochVec L m) = 1 := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hsqrt_sq : ((1 / (Real.sqrt L : ℂ)) * (1 / (Real.sqrt L : ℂ))) = (1 / (L : ℂ)) := by
    have hr : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hL_pos.le
    calc (1 / (Real.sqrt L : ℂ)) * (1 / (Real.sqrt L : ℂ))
        = 1 / ((Real.sqrt L : ℂ) * (Real.sqrt L : ℂ)) := by ring
      _ = 1 / (L : ℂ) := by rw [hr]
  have hstar_r : star (1 / (Real.sqrt L : ℂ)) = 1 / (Real.sqrt L : ℂ) := by
    simp [Complex.star_def]
  simp only [innerC, blochVec]
  have hterm : ∀ n : ZMod L,
      star ((1 / (Real.sqrt L : ℂ)) * Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (n.val : ℂ))) *
        ((1 / (Real.sqrt L : ℂ)) * Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (n.val : ℂ))) =
      1 / (L : ℂ) := by
    intro n
    have hexp : star (Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (n.val : ℂ))) *
        Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (n.val : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
        map_intCast, map_natCast]
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring
    rw [star_mul, hstar_r]
    calc star (Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (n.val : ℂ))) *
            (1 / (Real.sqrt L : ℂ)) *
          ((1 / (Real.sqrt L : ℂ)) *
            Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (n.val : ℂ)))
        = ((1 / (Real.sqrt L : ℂ)) * (1 / (Real.sqrt L : ℂ))) *
            (star (Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (n.val : ℂ))) *
              Complex.exp (Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (n.val : ℂ))) := by ring
      _ = (1 / (L : ℂ)) * 1 := by rw [hsqrt_sq, hexp]
      _ = 1 / (L : ℂ) := by ring
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  field_simp [hL_ne]

lemma blochVec_orth (L : ℕ) [NeZero L] {m₁ m₂ : ℤ} (hm : (m₁ : ZMod L) ≠ (m₂ : ZMod L)) :
    innerC (blochVec L m₁) (blochVec L m₂) = 0 := by
  have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  let ω : ℂ := Complex.exp (Complex.I * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℂ) / (L : ℂ)))
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    rcases h1 with ⟨q, hq⟩
    have hmul : ((m₂ - m₁ : ℤ) : ℂ) = (L : ℂ) * (q : ℂ) := by
      have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq' : (Complex.I * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℂ) / (L : ℂ))) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := hq
      have hq'' : ((m₂ - m₁ : ℤ) : ℂ) / (L : ℂ) * (2 * Real.pi * Complex.I) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        calc ((m₂ - m₁ : ℤ) : ℂ) / (L : ℂ) * (2 * Real.pi * Complex.I)
            = Complex.I * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℂ) / (L : ℂ)) := by ring
          _ = (q : ℂ) * (2 * Real.pi * Complex.I) := hq'
      have hdiv := mul_right_cancel₀ h2piI hq''
      calc ((m₂ - m₁ : ℤ) : ℂ) = (q : ℂ) * (L : ℂ) := (div_eq_iff hL_ne).mp hdiv
        _ = (L : ℂ) * (q : ℂ) := mul_comm _ _
    have hint : m₂ - m₁ = (L : ℤ) * q := by exact_mod_cast hmul
    have hdvd : (L : ℤ) ∣ m₂ - m₁ := ⟨q, hint⟩
    exact hm ((ZMod.intCast_eq_intCast_iff_dvd_sub m₁ m₂ L).mpr hdvd)
  have hω_pow : ω ^ L = 1 := by
    simp only [ω, ← Complex.exp_nat_mul]
    have harg : (L : ℂ) * (Complex.I * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℂ) / (L : ℂ))) =
        ((m₂ - m₁ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hL_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hgeom : (∑ k ∈ Finset.range L, ω ^ k) = 0 := by
    have hmul := geom_sum_mul ω L
    rw [hω_pow, sub_self] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hω_ne_one)
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hsqrt_sq : ((1 / (Real.sqrt L : ℂ)) * (1 / (Real.sqrt L : ℂ))) = (1 / (L : ℂ)) := by
    have hr : (Real.sqrt L : ℂ) * (Real.sqrt L : ℂ) = (L : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hL_pos.le
    calc (1 / (Real.sqrt L : ℂ)) * (1 / (Real.sqrt L : ℂ))
        = 1 / ((Real.sqrt L : ℂ) * (Real.sqrt L : ℂ)) := by ring
      _ = 1 / (L : ℂ) := by rw [hr]
  have hstar_r : star (1 / (Real.sqrt L : ℂ)) = 1 / (Real.sqrt L : ℂ) := by
    simp [Complex.star_def]
  simp only [innerC, blochVec]
  have hterm : ∀ n : ZMod L,
      star ((1 / (Real.sqrt L : ℂ)) * Complex.exp (Complex.I * (2 * Real.pi * (m₁ : ℂ) / (L : ℂ)) * (n.val : ℂ))) *
        ((1 / (Real.sqrt L : ℂ)) * Complex.exp (Complex.I * (2 * Real.pi * (m₂ : ℂ) / (L : ℂ)) * (n.val : ℂ))) =
      (1 / (L : ℂ)) * ω ^ n.val := by
    intro n
    have hexp_star : star (Complex.exp (Complex.I * (2 * Real.pi * (m₁ : ℂ) / (L : ℂ)) * (n.val : ℂ))) =
        Complex.exp (-Complex.I * (2 * Real.pi * (m₁ : ℂ) / (L : ℂ)) * (n.val : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_ofNat,
        map_intCast, map_natCast]
    rw [star_mul, hstar_r, hexp_star]
    have hpow : ω ^ n.val = Complex.exp (Complex.I * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℂ) / (L : ℂ)) * (n.val : ℂ)) := by
      simp only [ω, ← Complex.exp_nat_mul]; congr 1; ring
    rw [hpow]
    calc Complex.exp (-Complex.I * (2 * Real.pi * ↑m₁ / ↑L) * ↑n.val) * (1 / (Real.sqrt L : ℂ)) *
          ((1 / (Real.sqrt L : ℂ)) * Complex.exp (Complex.I * (2 * Real.pi * ↑m₂ / ↑L) * ↑n.val))
        = ((1 / (Real.sqrt L : ℂ)) * (1 / (Real.sqrt L : ℂ))) *
            (Complex.exp (-Complex.I * (2 * Real.pi * ↑m₁ / ↑L) * ↑n.val) *
              Complex.exp (Complex.I * (2 * Real.pi * ↑m₂ / ↑L) * ↑n.val)) := by ring
      _ = (1 / (L : ℂ)) * Complex.exp (Complex.I * (2 * Real.pi * ((m₂ - m₁ : ℤ) : ℂ) / (L : ℂ)) * (n.val : ℂ)) := by
          rw [hsqrt_sq, ← Complex.exp_add]
          congr 2; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hsum_zmod : (∑ n : ZMod L, ω ^ n.val) = ∑ k ∈ Finset.range L, ω ^ k := by
    refine Finset.sum_bij (fun n _ => n.val) ?_ ?_ ?_ ?_
    · intro n _; exact Finset.mem_range.mpr (ZMod.val_lt n)
    · intro a _ b _ hab; exact ZMod.val_injective L hab
    · intro k hk
      refine ⟨(k : ZMod L), Finset.mem_univ _, ?_⟩
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]
    · intro n _; rfl
  rw [hsum_zmod, hgeom, mul_zero]

lemma shiftMat_mulVec_blochVec (L : ℕ) [NeZero L] (k m : ℤ) :
    (shiftMat L k).mulVec (blochVec L m) =
      Complex.exp (-Complex.I * (2 * Real.pi * (m : ℂ) / (L : ℂ)) * (k : ℂ)) • blochVec L m := by
  ext r
  simp only [Matrix.mulVec, dotProduct, shiftMat, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (r - (k : ZMod L))]
  · simp only [sub_add_cancel, ↓reduceIte, one_mul, blochVec]
    have hmod : (((r - (k : ZMod L)).val : ℤ) : ZMod L) = ((r.val - k : ℤ) : ZMod L) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have hexp := zmod_exp_period L m ((r - (k : ZMod L)).val : ℤ) (r.val - k) hmod
    rw [show (((r - (k : ZMod L)).val : ℕ) : ℂ) = (((r - (k : ZMod L)).val : ℤ) : ℂ) by norm_cast,
      hexp]
    push_cast
    rw [mul_left_comm, ← Complex.exp_add]
    congr 3; ring
  · intro x _ hx
    have hne : r ≠ x + (k : ZMod L) := by
      intro h; apply hx; rw [h]; ring
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Corollary 3a (Exact Lattice Quantization Iff for 2D DFS, Wave 3A Refinement):**
    Bloch angles `-φ ± π/2` both lie on the `ZMod L` momentum grid `(2π / L) ℤ`
    iff `2 ∣ L` and `φ ∈ π/2 + (2π / L) ℤ`. -/
theorem cor3_dfs_lattice_quantization_iff (L : ℕ) (hL : 1 ≤ L) (φ : ℝ) :
    (∃ j k : ℤ,
      (-φ + Real.pi / 2 = 2 * Real.pi * (j : ℝ) / (L : ℝ)) ∧
      (-φ - Real.pi / 2 = 2 * Real.pi * (k : ℝ) / (L : ℝ))) ↔
    (2 ∣ L ∧ ∃ r : ℤ, φ = Real.pi / 2 + 2 * Real.pi * (r : ℝ) / (L : ℝ)) := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨j, k, hj, hk⟩
    have hdiff : Real.pi = 2 * Real.pi * ((j - k : ℤ) : ℝ) / (L : ℝ) := by
      calc Real.pi = (-φ + Real.pi / 2) - (-φ - Real.pi / 2) := by ring
        _ = 2 * Real.pi * (j : ℝ) / (L : ℝ) - 2 * Real.pi * (k : ℝ) / (L : ℝ) := by rw [hj, hk]
        _ = 2 * Real.pi * ((j - k : ℤ) : ℝ) / (L : ℝ) := by push_cast; ring
    have hL_eq : (L : ℝ) = 2 * ((j - k : ℤ) : ℝ) := by
      have h1 : Real.pi * (L : ℝ) = Real.pi * (2 * ((j - k : ℤ) : ℝ)) := by
        calc Real.pi * (L : ℝ) = (2 * Real.pi * ((j - k : ℤ) : ℝ) / (L : ℝ)) * (L : ℝ) := by rw [← hdiff]
          _ = Real.pi * (2 * ((j - k : ℤ) : ℝ)) := by field_simp [hL_pos.ne']
      exact mul_left_cancel₀ hpi_ne h1
    have hL_int : (L : ℤ) = 2 * (j - k) := by exact_mod_cast hL_eq
    have h2L : 2 ∣ L := by
      have hnonneg : 0 ≤ j - k := by linarith
      refine ⟨(j - k).toNat, ?_⟩
      zify
      rw [Int.toNat_of_nonneg hnonneg]
      exact hL_int
    refine ⟨h2L, -j, ?_⟩
    rw [show 2 * Real.pi * ((-j : ℤ) : ℝ) / (L : ℝ) = -(2 * Real.pi * (j : ℝ) / (L : ℝ)) by
      push_cast; ring]
    linarith [hj]
  · rintro ⟨⟨m, hm⟩, r, hφ⟩
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    refine ⟨-r, -r - (m : ℤ), ?_, ?_⟩
    · rw [hφ]; push_cast; ring
    · rw [hφ, hm]; push_cast; field_simp [hL_pos.ne', hm_ne]; ring

/-- Specialization `φ = 0`: the canonical `{|π/2⟩, |-π/2⟩}` DFS exists on `ZMod L` iff `4 ∣ L`. -/
theorem cor3_dfs_phi_zero_four_dvd_iff (L : ℕ) (hL : 1 ≤ L) :
    (∃ j k : ℤ,
      (Real.pi / 2 = 2 * Real.pi * (j : ℝ) / (L : ℝ)) ∧
      (-Real.pi / 2 = 2 * Real.pi * (k : ℝ) / (L : ℝ))) ↔
    4 ∣ L := by
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast hL
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · rintro ⟨j, _, hj, _⟩
    have hL_eq : (L : ℝ) = 4 * (j : ℝ) := by
      have h1 : Real.pi * (L : ℝ) = Real.pi * (4 * (j : ℝ)) := by
        calc Real.pi * (L : ℝ) = 2 * (Real.pi / 2) * (L : ℝ) := by ring
          _ = 2 * (2 * Real.pi * (j : ℝ) / (L : ℝ)) * (L : ℝ) := by rw [hj]
          _ = Real.pi * (4 * (j : ℝ)) := by field_simp [hL_pos.ne']; ring
      exact mul_left_cancel₀ hpi_ne h1
    have hL_int : (L : ℤ) = 4 * j := by exact_mod_cast hL_eq
    have hj_nonneg : 0 ≤ j := by linarith
    refine ⟨j.toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hj_nonneg]
    exact hL_int
  · rintro ⟨m, hm⟩
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    refine ⟨m, -m, ?_, ?_⟩ <;> (rw [hm]; push_cast; field_simp [hL_pos.ne', hm_ne]; ring)

private lemma dfs_unitary_subspace_channel {α : Type*} [Fintype α] [DecidableEq α]
    (P U : Matrix α α ℂ) (K : Fin 3 → Matrix α α ℂ) (lam : Fin 3 → ℂ)
    (hP_herm : Pᴴ = P) (hP_idem : P * P = P) (hU_unit : Uᴴ * U = 1)
    (hKP : ∀ e : Fin 3, K e * P = lam e • (U * P))
    (hPK : ∀ e : Fin 3, P * K e = K e * P)
    (hP_UP : P * (U * P) = U * P)
    (hlam_norm : star (lam 0) * lam 0 + star (lam 1) * lam 1 = 1)
    (hlam2 : lam 2 = 0)
    (ρ : Matrix α α ℂ) (hρ : P * ρ * P = ρ) :
    (∑ e : Fin 3, K e * ρ * (K e)ᴴ) = U * ρ * Uᴴ ∧
    ((∑ e : Fin 3, K e * ρ * (K e)ᴴ) * (∑ e : Fin 3, K e * ρ * (K e)ᴴ)).trace = (ρ * ρ).trace ∧
    (∑ e : Fin 3, (K e)ᴴ * (∑ e' : Fin 3, K e' * ρ * (K e')ᴴ) * K e) = ρ := by
  have hPK_adj : ∀ e : Fin 3, P * (K e)ᴴ = star (lam e) • (P * Uᴴ) := by
    intro e
    have h := congrArg Matrix.conjTranspose (hKP e)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hP_herm] using h
  have hK_adj_UP : ∀ e : Fin 3, (K e)ᴴ * (U * P) = star (lam e) • P := by
    intro e
    have hP_Kadj : (K e)ᴴ * P = P * (K e)ᴴ := by
      have h := congrArg Matrix.conjTranspose (hPK e)
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm] at h
      exact h
    calc (K e)ᴴ * (U * P)
        = (K e)ᴴ * (P * (U * P)) := by rw [hP_UP]
      _ = ((K e)ᴴ * P) * (U * P) := by simp only [Matrix.mul_assoc]
      _ = (P * (K e)ᴴ) * (U * P) := by rw [hP_Kadj]
      _ = (star (lam e) • (P * Uᴴ)) * (U * P) := by rw [hPK_adj e]
      _ = star (lam e) • (P * (Uᴴ * U) * P) := by
            rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = star (lam e) • P := by rw [hU_unit, Matrix.mul_one, hP_idem]
  have hPU_K : ∀ e : Fin 3, (P * Uᴴ) * K e = lam e • P := by
    intro e
    have h := congrArg Matrix.conjTranspose (hK_adj_UP e)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_conjTranspose, hP_herm, star_star] using h
  have hch : (∑ e : Fin 3, K e * ρ * (K e)ᴴ) = U * ρ * Uᴴ := by
    conv_lhs => rw [← hρ]
    simp only [Fin.sum_univ_three]
    have ht : ∀ e : Fin 3, K e * (P * ρ * P) * (K e)ᴴ = (K e * P) * ρ * (P * (K e)ᴴ) := by
      intro e; simp only [Matrix.mul_assoc]
    simp_rw [ht, hKP, hPK_adj, hlam2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_zero, zero_mul, mul_zero,
      zero_smul, add_zero]
    rw [← add_smul, hlam_norm, one_smul]
    calc (U * P) * ρ * (P * Uᴴ)
        = U * (P * ρ * P) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * ρ * Uᴴ := by rw [hρ]
  have hpurity : ((∑ e : Fin 3, K e * ρ * (K e)ᴴ) *
      (∑ e : Fin 3, K e * ρ * (K e)ᴴ)).trace = (ρ * ρ).trace := by
    rw [hch]
    calc ((U * ρ * Uᴴ) * (U * ρ * Uᴴ)).trace
        = (U * ρ * (Uᴴ * U) * ρ * Uᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (U * (ρ * ρ) * Uᴴ).trace := by rw [hU_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (Uᴴ * (U * (ρ * ρ))).trace := Matrix.trace_mul_comm _ _
      _ = (ρ * ρ).trace := by rw [← Matrix.mul_assoc, hU_unit, Matrix.one_mul]
  have hrec : (∑ e : Fin 3, (K e)ᴴ * (∑ e' : Fin 3, K e' * ρ * (K e')ᴴ) * K e) = ρ := by
    rw [hch]
    conv_lhs => rw [← hρ]
    simp only [Fin.sum_univ_three]
    have ht : ∀ e : Fin 3, (K e)ᴴ * (U * (P * ρ * P) * Uᴴ) * K e =
        ((K e)ᴴ * (U * P)) * ρ * ((P * Uᴴ) * K e) := by
      intro e; simp only [Matrix.mul_assoc]
    simp_rw [ht, hK_adj_UP, hPU_K, hlam2]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_zero, zero_mul, zero_smul, add_zero]
    have hcoeff : lam 0 * star (lam 0) + lam 1 * star (lam 1) = 1 := by
      rw [mul_comm (lam 0) _, mul_comm (lam 1) _, hlam_norm]
    rw [← add_smul, hcoeff, one_smul, hρ]
  exact ⟨hch, hpurity, hrec⟩

/-- **Corollary 3b (Exact 2D Unitary Decoherence-Free Subspace on `ZMod L` in Regime B):**
    Whenever `2 ∣ L` (`L ≥ 5`), `p_+ = p_- = p` (`0 < p`, `2p ≤ 1`), `γ = 1`, and
    `φ = π/2 + 2π r / L`, the 2D Bloch subspace `C_DFS = span{|θ_j⟩, |θ_k⟩}`
    (`j = -r`, `k = -r - L/2`) is an exact unitary DFS:
    `D.channel ρ = U_DFS ρ U_DFSᴴ`, purity is preserved, and `R_{I/L}(E(ρ)) = ρ`
    for EVERY pure or mixed state `ρ` supported in `C_DFS`. -/
theorem cor3_regimeB_2d_dfs (L : ℕ) [NeZero L] (hL : 5 ≤ L) (hL2 : 2 ∣ L) (r : ℤ)
    (p : ℝ) (hp : 0 < p) (h2p : 2 * p ≤ 1) :
    let φ : ℝ := Real.pi / 2 + 2 * Real.pi * (r : ℝ) / (L : ℝ)
    let D := regimeBDilation L p φ hp h2p
    let j : ℤ := -r
    let k : ℤ := -r - ((L / 2 : ℕ) : ℤ)
    let ψ₁ := blochVec L j
    let ψ₂ := blochVec L k
    let P_DFS : Matrix (ZMod L) (ZMod L) ℂ :=
      Matrix.vecMulVec ψ₁ (star ψ₁) + Matrix.vecMulVec ψ₂ (star ψ₂)
    let ω : ℂ := ((1 - 4 * p : ℝ) : ℂ) -
      2 * Complex.I * (Real.sqrt (2 * p * (1 - 2 * p)) : ℂ)
    let U_DFS : Matrix (ZMod L) (ZMod L) ℂ :=
      ω • Matrix.vecMulVec ψ₁ (star ψ₁) + Matrix.vecMulVec ψ₂ (star ψ₂) + (1 - P_DFS)
    P_DFSᴴ = P_DFS ∧
      P_DFS * P_DFS = P_DFS ∧
      P_DFS.trace = 2 ∧
      U_DFSᴴ * U_DFS = 1 ∧
      (∀ ρ : Matrix (ZMod L) (ZMod L) ℂ, P_DFS * ρ * P_DFS = ρ →
        D.channel ρ = U_DFS * ρ * U_DFSᴴ ∧
        (D.channel ρ * D.channel ρ).trace = (ρ * ρ).trace ∧
        D.dualChannel (D.channel ρ) = ρ) := by
  intro φ D j k ψ₁ ψ₂ P_DFS ω U_DFS
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  have hL_ne : (L : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hj_ne_k : (j : ZMod L) ≠ (k : ZMod L) := by
    intro hjk
    have hdvd : (L : ℤ) ∣ k - j := (ZMod.intCast_eq_intCast_iff_dvd_sub j k L).mp hjk
    have hkj : k - j = -((L / 2 : ℕ) : ℤ) := by simp only [j, k]; ring
    rw [hkj, dvd_neg] at hdvd
    have hle := Int.le_of_dvd (by exact_mod_cast (by omega : 0 < L / 2)) hdvd
    omega
  have h11 : innerC ψ₁ ψ₁ = 1 := blochVec_norm L j
  have h22 : innerC ψ₂ ψ₂ = 1 := blochVec_norm L k
  have h12 : innerC ψ₁ ψ₂ = 0 := blochVec_orth L hj_ne_k
  have h21 : innerC ψ₂ ψ₁ = 0 := blochVec_orth L hj_ne_k.symm
  -- Rank-1 outer product helper identities
  have houter_herm : ∀ u : ZMod L → ℂ, (Matrix.vecMulVec u (star u))ᴴ = Matrix.vecMulVec u (star u) := by
    intro u; ext a b
    simp [Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, mul_comm]
  have houter_mul : ∀ u v : ZMod L → ℂ,
      Matrix.vecMulVec u (star u) * Matrix.vecMulVec v (star v) =
        (innerC u v) • Matrix.vecMulVec u (star v) := by
    intro u v; ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, innerC,
      Pi.star_apply]
    calc (∑ x : ZMod L, u a * star (u x) * (v x * star (v b)))
        = u a * (∑ x : ZMod L, star (u x) * v x) * star (v b) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => by ring
      _ = (∑ x : ZMod L, star (u x) * v x) * (u a * star (v b)) := by ring
  have houter_trace : ∀ u : ZMod L → ℂ,
      (Matrix.vecMulVec u (star u)).trace = innerC u u := by
    intro u
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, innerC, Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => mul_comm _ _
  have houter_mulVec : ∀ (A : Matrix (ZMod L) (ZMod L) ℂ) (u : ZMod L → ℂ) (c : ℂ),
      A.mulVec u = c • u → A * Matrix.vecMulVec u (star u) = c • Matrix.vecMulVec u (star u) := by
    intro A u c hAu
    ext a b
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, Pi.star_apply]
    have hcol : (∑ x : ZMod L, A a x * u x) = c * u a := by
      have h := congrFun hAu a
      simpa [Matrix.mulVec, dotProduct] using h
    calc (∑ x : ZMod L, A a x * (u x * star (u b)))
        = (∑ x : ZMod L, A a x * u x) * star (u b) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = c * (u a * star (u b)) := by rw [hcol, mul_assoc]
  have hP1 : Matrix.vecMulVec ψ₁ (star ψ₁) * Matrix.vecMulVec ψ₁ (star ψ₁) =
      Matrix.vecMulVec ψ₁ (star ψ₁) := by rw [houter_mul, h11, one_smul]
  have hP2 : Matrix.vecMulVec ψ₂ (star ψ₂) * Matrix.vecMulVec ψ₂ (star ψ₂) =
      Matrix.vecMulVec ψ₂ (star ψ₂) := by rw [houter_mul, h22, one_smul]
  have hP12 : Matrix.vecMulVec ψ₁ (star ψ₁) * Matrix.vecMulVec ψ₂ (star ψ₂) = 0 := by
    rw [houter_mul, h12, zero_smul]
  have hP21 : Matrix.vecMulVec ψ₂ (star ψ₂) * Matrix.vecMulVec ψ₁ (star ψ₁) = 0 := by
    rw [houter_mul, h21, zero_smul]
  have hP_herm : P_DFSᴴ = P_DFS := by
    simp only [P_DFS, Matrix.conjTranspose_add, houter_herm]
  have hP_idem : P_DFS * P_DFS = P_DFS := by
    simp only [P_DFS, Matrix.add_mul, Matrix.mul_add, hP1, hP2, hP12, hP21, add_zero, zero_add]
  have hP_trace : P_DFS.trace = 2 := by
    simp only [P_DFS, Matrix.trace_add, houter_trace, h11, h22]; norm_num
  have hω_unit : star ω * ω = 1 := by
    have h2p_nonneg : 0 ≤ 2 * p * (1 - 2 * p) := by nlinarith
    have hsq : Real.sqrt (2 * p * (1 - 2 * p)) * Real.sqrt (2 * p * (1 - 2 * p)) =
        2 * p * (1 - 2 * p) := Real.mul_self_sqrt h2p_nonneg
    have hstar : star ω = ((1 - 4 * p : ℝ) : ℂ) +
        2 * Complex.I * (Real.sqrt (2 * p * (1 - 2 * p)) : ℂ) := by
      simp [ω, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    rw [hstar]
    have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc (((1 - 4 * p : ℝ) : ℂ) + 2 * Complex.I * (Real.sqrt (2 * p * (1 - 2 * p)) : ℂ)) *
          (((1 - 4 * p : ℝ) : ℂ) - 2 * Complex.I * (Real.sqrt (2 * p * (1 - 2 * p)) : ℂ))
        = ((1 - 4 * p : ℝ) : ℂ) ^ 2 -
            4 * (Complex.I * Complex.I) * ((Real.sqrt (2 * p * (1 - 2 * p)) : ℂ) *
              (Real.sqrt (2 * p * (1 - 2 * p)) : ℂ)) := by ring
      _ = ((1 - 4 * p : ℝ) : ℂ) ^ 2 + 4 * ((2 * p * (1 - 2 * p) : ℝ) : ℂ) := by
          rw [hi2, show (Real.sqrt (2 * p * (1 - 2 * p)) : ℂ) *
              (Real.sqrt (2 * p * (1 - 2 * p)) : ℂ) = ((2 * p * (1 - 2 * p) : ℝ) : ℂ) by
              exact_mod_cast hsq]
          ring
      _ = 1 := by push_cast; ring
  have hU_unit : U_DFSᴴ * U_DFS = 1 := by
    let P₁ := Matrix.vecMulVec ψ₁ (star ψ₁)
    let P₂ := Matrix.vecMulVec ψ₂ (star ψ₂)
    let Q := 1 - P_DFS
    have hQ_herm : Qᴴ = Q := by simp [Q, hP_herm]
    have hQ_idem : Q * Q = Q := by
      calc (1 - P_DFS) * (1 - P_DFS) = 1 - P_DFS - P_DFS + P_DFS * P_DFS := by
            simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
            abel
        _ = 1 - P_DFS := by rw [hP_idem]; abel
    have hP1_Q : P₁ * Q = 0 := by
      calc P₁ * (1 - (P₁ + P₂)) = P₁ - P₁ * P₁ - P₁ * P₂ := by
            simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one]; abel
        _ = 0 := by rw [hP1, hP12]; abel
    have hQ_P1 : Q * P₁ = 0 := by
      calc (1 - (P₁ + P₂)) * P₁ = P₁ - P₁ * P₁ - P₂ * P₁ := by
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul]; abel
        _ = 0 := by rw [hP1, hP21]; abel
    have hP2_Q : P₂ * Q = 0 := by
      calc P₂ * (1 - (P₁ + P₂)) = P₂ - P₂ * P₁ - P₂ * P₂ := by
            simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one]; abel
        _ = 0 := by rw [hP21, hP2]; abel
    have hQ_P2 : Q * P₂ = 0 := by
      calc (1 - (P₁ + P₂)) * P₂ = P₂ - P₁ * P₂ - P₂ * P₂ := by
            simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul]; abel
        _ = 0 := by rw [hP12, hP2]; abel
    have hP1' : P₁ * P₁ = P₁ := hP1
    have hP2' : P₂ * P₂ = P₂ := hP2
    have hP12' : P₁ * P₂ = 0 := hP12
    have hP21' : P₂ * P₁ = 0 := hP21
    have hP1_herm : P₁ᴴ = P₁ := houter_herm ψ₁
    have hP2_herm : P₂ᴴ = P₂ := houter_herm ψ₂
    have hU_adj : U_DFSᴴ = star ω • P₁ + P₂ + Q := by
      change (ω • P₁ + P₂ + Q)ᴴ = star ω • P₁ + P₂ + Q
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hP1_herm, hP2_herm, hQ_herm]
    rw [hU_adj]
    change (star ω • P₁ + P₂ + Q) * (ω • P₁ + P₂ + Q) = 1
    have hω_unit' : ω * star ω = 1 := by rw [mul_comm]; exact hω_unit
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      hω_unit, hω_unit', one_smul, hP1', hP12', hP1_Q, hP21', hP2', hP2_Q, hQ_P1, hQ_P2, hQ_idem,
      smul_zero, add_zero, zero_add]
    simp only [Q, P_DFS, P₁, P₂, add_sub_cancel]
  -- Exact Kraus action on ψ₁ and ψ₂
  have hK2_zero : D.krausOp 2 = 0 := by
    simp [ZGradedDilation.krausOp, D, regimeBDilation, Branch.sum_univ]
  have hθj : (2 * Real.pi * (j : ℂ) / (L : ℂ)) = (-φ + Real.pi / 2 : ℝ) := by
    have h1 : (-φ + Real.pi / 2 : ℝ) = 2 * Real.pi * (j : ℝ) / (L : ℝ) := by
      simp only [φ, j]; push_cast; ring
    exact_mod_cast h1.symm
  have hθk : (2 * Real.pi * (k : ℂ) / (L : ℂ)) = (-φ - Real.pi / 2 : ℝ) := by
    rcases hL2 with ⟨m, hm⟩
    have hm_int : (((L / 2 : ℕ) : ℤ) : ℝ) = (L : ℝ) / 2 := by
      rw [hm, Nat.mul_div_right m (by norm_num)]; push_cast; ring
    have h1 : (-φ - Real.pi / 2 : ℝ) = 2 * Real.pi * (k : ℝ) / (L : ℝ) := by
      simp only [φ, k, Int.cast_sub, Int.cast_neg, hm_int]
      field_simp [hL_pos.ne']; ring
    exact_mod_cast h1.symm
  have hS_j : ∀ s : ℤ, (shiftMat L s).mulVec ψ₁ =
      Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ) * (s : ℂ)) • ψ₁ := by
    intro s; rw [shiftMat_mulVec_blochVec, hθj]
  have hS_k : ∀ s : ℤ, (shiftMat L s).mulVec ψ₂ =
      Complex.exp (-Complex.I * ((-φ - Real.pi / 2 : ℝ) : ℂ) * (s : ℂ)) • ψ₂ := by
    intro s; rw [shiftMat_mulVec_blochVec, hθk]
  have hexp_pi2 : Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hexp_neg_pi2 : Complex.exp (-Complex.I * (Real.pi / 2 : ℂ)) = -Complex.I := by
    rw [show -Complex.I * (Real.pi / 2 : ℂ) = (-(Real.pi / 2 : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  -- Eigenvalues lam₀, lam₁ at θ_k = -φ - π/2
  let p0 := 1 - 2 * p
  let lam₀ : ℂ := Complex.exp (Complex.I * (φ : ℂ)) *
    ((Real.sqrt p : ℂ) * Complex.I + ((Real.sqrt (p0 / 2) : ℝ) : ℂ))
  let lam₁ : ℂ := Complex.exp (-Complex.I * (φ : ℂ)) *
    (-(Real.sqrt p : ℂ) * Complex.I - ((Real.sqrt (p0 / 2) : ℝ) : ℂ))
  have hp0_nonneg : 0 ≤ p0 := by linarith
  have hsqrt_p0_half : (Real.sqrt p0 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) =
      ((Real.sqrt (p0 / 2) : ℝ) : ℂ) := by
    have hr : Real.sqrt p0 * (1 / Real.sqrt 2) = Real.sqrt (p0 / 2) := by
      rw [mul_one_div, ← Real.sqrt_div hp0_nonneg]
    exact_mod_cast hr
  have hK0_ψ₂ : (D.krausOp 0).mulVec ψ₂ = lam₀ • ψ₂ := by
    simp only [ZGradedDilation.krausOp, D, regimeBDilation, Branch.sum_univ, Branch.toInt_plus,
      Branch.toInt_zero, Branch.toInt_minus, Matrix.cons_val_zero, Matrix.add_mulVec,
      Matrix.smul_mulVec, hS_k, smul_smul, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one,
      zero_mul, zero_smul, add_zero]
    have h1 : Complex.exp (-Complex.I * ((-φ - Real.pi / 2 : ℝ) : ℂ) * (1 : ℤ)) =
        Complex.exp (Complex.I * (φ : ℂ)) * Complex.I := by
      have hsplit : -Complex.I * ((-φ - Real.pi / 2 : ℝ) : ℂ) * ((1 : ℤ) : ℂ) =
          Complex.I * (φ : ℂ) + Complex.I * (Real.pi / 2 : ℂ) := by push_cast; ring
      rw [hsplit, Complex.exp_add, hexp_pi2]
    rw [h1, ← add_smul]
    congr 1
    rw [show (Real.sqrt (1 - 2 * p) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ↑φ)) =
        ((Real.sqrt (p0 / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ↑φ) by
      rw [← mul_assoc, show (1 - 2 * p) = p0 from rfl, hsqrt_p0_half]]
    dsimp only [lam₀, p0]; ring
  have hK1_ψ₂ : (D.krausOp 1).mulVec ψ₂ = lam₁ • ψ₂ := by
    simp only [ZGradedDilation.krausOp, D, regimeBDilation, Branch.sum_univ, Branch.toInt_plus,
      Branch.toInt_zero, Branch.toInt_minus, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.add_mulVec, Matrix.smul_mulVec, hS_k, smul_smul, Int.cast_zero,
      mul_zero, Complex.exp_zero, mul_one, zero_mul, zero_smul, zero_add]
    have h1 : Complex.exp (-Complex.I * ((-φ - Real.pi / 2 : ℝ) : ℂ) * (-1 : ℤ)) =
        Complex.exp (-Complex.I * (φ : ℂ)) * (-Complex.I) := by
      have hsplit : -Complex.I * ((-φ - Real.pi / 2 : ℝ) : ℂ) * ((-1 : ℤ) : ℂ) =
          -Complex.I * (φ : ℂ) + -Complex.I * (Real.pi / 2 : ℂ) := by push_cast; ring
      rw [hsplit, Complex.exp_add, hexp_neg_pi2]
    rw [h1, ← add_smul]
    congr 1
    dsimp only [lam₁, p0]
    calc (Real.sqrt (1 - 2 * p) : ℂ) * (-((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ↑φ)) +
          (Real.sqrt p : ℂ) * (Complex.exp (-Complex.I * ↑φ) * -Complex.I)
        = Complex.exp (-Complex.I * ↑φ) *
            (-(Real.sqrt p : ℂ) * Complex.I - (Real.sqrt (1 - 2 * p) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by ring
      _ = Complex.exp (-Complex.I * ↑φ) *
            (-(Real.sqrt p : ℂ) * Complex.I - ((Real.sqrt ((1 - 2 * p) / 2) : ℝ) : ℂ)) := by
          rw [show (1 - 2 * p) = p0 from rfl, hsqrt_p0_half]
  -- Eigenvalues at θ_j = -φ + π/2 equal ω * λ_e
  have hω_id_pos :
      -(Real.sqrt p : ℂ) * Complex.I + ((Real.sqrt (p0 / 2) : ℝ) : ℂ) =
      ω * ((Real.sqrt p : ℂ) * Complex.I + ((Real.sqrt (p0 / 2) : ℝ) : ℂ)) := by
    have hi2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hp_sq : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hp.le
    have hp0_sq : ((Real.sqrt (p0 / 2) : ℝ) : ℂ) * ((Real.sqrt (p0 / 2) : ℝ) : ℂ) = ((p0 / 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by linarith : 0 ≤ p0 / 2)
    have hprod : (Real.sqrt p : ℂ) * ((Real.sqrt (p0 / 2) : ℝ) : ℂ) * 2 =
        (Real.sqrt (2 * p * (1 - 2 * p)) : ℂ) := by
      have hr : Real.sqrt p * Real.sqrt (p0 / 2) * 2 = Real.sqrt (2 * p * (1 - 2 * p)) := by
        calc Real.sqrt p * Real.sqrt (p0 / 2) * 2
            = Real.sqrt (p * (p0 / 2)) * Real.sqrt (2 ^ 2) := by
              rw [← Real.sqrt_mul hp.le, Real.sqrt_sq (by norm_num)]
          _ = Real.sqrt (p * (p0 / 2) * 2 ^ 2) := by
              rw [← Real.sqrt_mul (mul_nonneg hp.le (div_nonneg hp0_nonneg (by norm_num)))]
          _ = Real.sqrt (2 * p * (1 - 2 * p)) := by congr 1; simp [p0]; ring
      exact_mod_cast hr
    have hrhs : ω * ((Real.sqrt p : ℂ) * Complex.I + ((Real.sqrt (p0 / 2) : ℝ) : ℂ)) =
        (Real.sqrt p : ℂ) * Complex.I * ((1 - 4 * p : ℝ) : ℂ) +
        ((Real.sqrt (p0 / 2) : ℝ) : ℂ) * ((1 - 4 * p : ℝ) : ℂ) -
        2 * (Complex.I * Complex.I) * (Real.sqrt p : ℂ) * (Real.sqrt (2 * p * (1 - 2 * p)) : ℂ) -
        2 * Complex.I * ((Real.sqrt (p0 / 2) : ℝ) : ℂ) * (Real.sqrt (2 * p * (1 - 2 * p)) : ℂ) := by
      simp only [ω]; ring
    rw [hrhs, hi2, ← hprod]
    symm
    calc (Real.sqrt p : ℂ) * Complex.I * ↑(1 - 4 * p) + ↑(Real.sqrt (p0 / 2)) * ↑(1 - 4 * p) -
          2 * (-1) * (Real.sqrt p : ℂ) * ((Real.sqrt p : ℂ) * ↑(Real.sqrt (p0 / 2)) * 2) -
          2 * Complex.I * ↑(Real.sqrt (p0 / 2)) * ((Real.sqrt p : ℂ) * ↑(Real.sqrt (p0 / 2)) * 2)
        = (Real.sqrt p : ℂ) * Complex.I * (↑(1 - 4 * p) - 4 * (↑(Real.sqrt (p0 / 2)) * ↑(Real.sqrt (p0 / 2)))) +
            ↑(Real.sqrt (p0 / 2)) * (↑(1 - 4 * p) + 4 * ((Real.sqrt p : ℂ) * (Real.sqrt p : ℂ))) := by ring
      _ = (Real.sqrt p : ℂ) * Complex.I * (-1) + ↑(Real.sqrt (p0 / 2)) * 1 := by
          rw [hp_sq, hp0_sq]; dsimp only [p0]; push_cast; ring
      _ = -(Real.sqrt p : ℂ) * Complex.I + ↑(Real.sqrt (p0 / 2)) := by ring
  have hK0_ψ₁ : (D.krausOp 0).mulVec ψ₁ = (ω * lam₀) • ψ₁ := by
    simp only [ZGradedDilation.krausOp, D, regimeBDilation, Branch.sum_univ, Branch.toInt_plus,
      Branch.toInt_zero, Branch.toInt_minus, Matrix.cons_val_zero, Matrix.add_mulVec,
      Matrix.smul_mulVec, hS_j, smul_smul, Int.cast_zero, mul_zero, Complex.exp_zero, mul_one,
      zero_mul, zero_smul, add_zero]
    have h1 : Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ) * (1 : ℤ)) =
        Complex.exp (Complex.I * (φ : ℂ)) * (-Complex.I) := by
      have hsplit : -Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ) * ((1 : ℤ) : ℂ) =
          Complex.I * (φ : ℂ) + -Complex.I * (Real.pi / 2 : ℂ) := by push_cast; ring
      rw [hsplit, Complex.exp_add, hexp_neg_pi2]
    rw [h1, ← add_smul]
    congr 1
    dsimp only [lam₀]
    calc (Real.sqrt p : ℂ) * (Complex.exp (Complex.I * ↑φ) * -Complex.I) +
          (Real.sqrt (1 - 2 * p) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ↑φ))
        = Complex.exp (Complex.I * ↑φ) *
            (-(Real.sqrt p : ℂ) * Complex.I + (Real.sqrt p0 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
          dsimp only [p0]; ring
      _ = Complex.exp (Complex.I * ↑φ) *
            (ω * ((Real.sqrt p : ℂ) * Complex.I + ((Real.sqrt (p0 / 2) : ℝ) : ℂ))) := by
          rw [hsqrt_p0_half, hω_id_pos]
      _ = ω * (Complex.exp (Complex.I * ↑φ) * ((Real.sqrt p : ℂ) * Complex.I + ((Real.sqrt (p0 / 2) : ℝ) : ℂ))) := by ring
  have hK1_ψ₁ : (D.krausOp 1).mulVec ψ₁ = (ω * lam₁) • ψ₁ := by
    simp only [ZGradedDilation.krausOp, D, regimeBDilation, Branch.sum_univ, Branch.toInt_plus,
      Branch.toInt_zero, Branch.toInt_minus, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.add_mulVec, Matrix.smul_mulVec, hS_j, smul_smul, Int.cast_zero,
      mul_zero, Complex.exp_zero, mul_one, zero_mul, zero_smul, zero_add]
    have h1 : Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ) * (-1 : ℤ)) =
        Complex.exp (-Complex.I * (φ : ℂ)) * Complex.I := by
      have hsplit : -Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ) * ((-1 : ℤ) : ℂ) =
          -Complex.I * (φ : ℂ) + Complex.I * (Real.pi / 2 : ℂ) := by push_cast; ring
      rw [hsplit, Complex.exp_add, hexp_pi2]
    rw [h1, ← add_smul]
    congr 1
    dsimp only [lam₁]
    calc (Real.sqrt (1 - 2 * p) : ℂ) * (-((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * ↑φ)) +
          (Real.sqrt p : ℂ) * (Complex.exp (-Complex.I * ↑φ) * Complex.I)
        = -Complex.exp (-Complex.I * ↑φ) *
            (-(Real.sqrt p : ℂ) * Complex.I + (Real.sqrt p0 : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) := by
          dsimp only [p0]; ring
      _ = -Complex.exp (-Complex.I * ↑φ) *
            (ω * ((Real.sqrt p : ℂ) * Complex.I + ((Real.sqrt (p0 / 2) : ℝ) : ℂ))) := by
          rw [hsqrt_p0_half, hω_id_pos]
      _ = ω * (Complex.exp (-Complex.I * ↑φ) * (-(Real.sqrt p : ℂ) * Complex.I - ((Real.sqrt (p0 / 2) : ℝ) : ℂ))) := by ring
  have hlam_norm : star lam₀ * lam₀ + star lam₁ * lam₁ = 1 := by
    have hstar_exp1 : star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have hstar_exp2 : star (Complex.exp (-Complex.I * (φ : ℂ))) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
    have hp_sq : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
      rw [sq]; exact_mod_cast Real.mul_self_sqrt hp.le
    have hp0_sq : ((Real.sqrt (p0 / 2) : ℝ) : ℂ) ^ 2 = ((p0 / 2 : ℝ) : ℂ) := by
      rw [sq]; exact_mod_cast Real.mul_self_sqrt (by linarith : 0 ≤ p0 / 2)
    have hterm0 : star lam₀ * lam₀ = (p : ℂ) + ((p0 / 2 : ℝ) : ℂ) := by
      have hconj : star ((Real.sqrt p : ℂ) * Complex.I + ((Real.sqrt (p0 / 2) : ℝ) : ℂ)) =
          -(Real.sqrt p : ℂ) * Complex.I + ((Real.sqrt (p0 / 2) : ℝ) : ℂ) := by
        simp [Complex.conj_I, Complex.conj_ofReal]
      simp only [lam₀, star_mul, hconj]
      calc (-(Real.sqrt p : ℂ) * Complex.I + ↑(Real.sqrt (p0 / 2))) *
              star (Complex.exp (Complex.I * ↑φ)) *
              (Complex.exp (Complex.I * ↑φ) * ((Real.sqrt p : ℂ) * Complex.I + ↑(Real.sqrt (p0 / 2))))
          = (star (Complex.exp (Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑φ)) *
              (-((Real.sqrt p : ℂ) ^ 2 * Complex.I ^ 2) + ((Real.sqrt (p0 / 2) : ℝ) : ℂ) ^ 2) := by ring
        _ = 1 * (-((p : ℂ) * (-1)) + ((p0 / 2 : ℝ) : ℂ)) := by
            rw [hstar_exp1, hp_sq, hp0_sq, Complex.I_sq]
        _ = (p : ℂ) + ((p0 / 2 : ℝ) : ℂ) := by ring
    have hterm1 : star lam₁ * lam₁ = (p : ℂ) + ((p0 / 2 : ℝ) : ℂ) := by
      have hconj : star (-(Real.sqrt p : ℂ) * Complex.I - ((Real.sqrt (p0 / 2) : ℝ) : ℂ)) =
          (Real.sqrt p : ℂ) * Complex.I - ((Real.sqrt (p0 / 2) : ℝ) : ℂ) := by
        simp [Complex.conj_I, Complex.conj_ofReal]
      simp only [lam₁, star_mul, hconj]
      calc ((Real.sqrt p : ℂ) * Complex.I - ↑(Real.sqrt (p0 / 2))) *
              star (Complex.exp (-Complex.I * ↑φ)) *
              (Complex.exp (-Complex.I * ↑φ) * (-(Real.sqrt p : ℂ) * Complex.I - ↑(Real.sqrt (p0 / 2))))
          = (star (Complex.exp (-Complex.I * ↑φ)) * Complex.exp (-Complex.I * ↑φ)) *
              (-((Real.sqrt p : ℂ) ^ 2 * Complex.I ^ 2) + ((Real.sqrt (p0 / 2) : ℝ) : ℂ) ^ 2) := by ring
        _ = 1 * (-((p : ℂ) * (-1)) + ((p0 / 2 : ℝ) : ℂ)) := by
            rw [hstar_exp2, hp_sq, hp0_sq, Complex.I_sq]
        _ = (p : ℂ) + ((p0 / 2 : ℝ) : ℂ) := by ring
    rw [hterm0, hterm1]
    simp only [p0]; push_cast; ring
  have hUP : U_DFS * P_DFS = ω • Matrix.vecMulVec ψ₁ (star ψ₁) + Matrix.vecMulVec ψ₂ (star ψ₂) := by
    let P₁ := Matrix.vecMulVec ψ₁ (star ψ₁)
    let P₂ := Matrix.vecMulVec ψ₂ (star ψ₂)
    have hP1' : P₁ * P₁ = P₁ := hP1
    have hP2' : P₂ * P₂ = P₂ := hP2
    have hP12' : P₁ * P₂ = 0 := hP12
    have hP21' : P₂ * P₁ = 0 := hP21
    have h1Q : (1 - P_DFS) * P_DFS = 0 := by
      calc (1 - P_DFS) * P_DFS = P_DFS - P_DFS * P_DFS := by simp [Matrix.sub_mul]
        _ = 0 := by rw [hP_idem, sub_self]
    calc U_DFS * P_DFS
        = (ω • P₁ + P₂ + (1 - P_DFS)) * (P₁ + P₂) := rfl
      _ = (ω • P₁ + P₂) * (P₁ + P₂) + (1 - P_DFS) * P_DFS := by
          rw [Matrix.add_mul]
      _ = ω • (P₁ * P₁) + ω • (P₁ * P₂) + P₂ * P₁ + P₂ * P₂ + 0 := by
          rw [h1Q, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul]
          abel
      _ = ω • P₁ + P₂ := by rw [hP1', hP12', hP21', hP2']; simp
  have hKP : ∀ e : Fin 3, D.krausOp e * P_DFS =
      (match e with | 0 => lam₀ | 1 => lam₁ | 2 => 0) • (U_DFS * P_DFS) := by
    intro e
    fin_cases e
    · change D.krausOp 0 * P_DFS = lam₀ • (U_DFS * P_DFS)
      rw [show P_DFS = Matrix.vecMulVec ψ₁ (star ψ₁) + Matrix.vecMulVec ψ₂ (star ψ₂) from rfl,
        Matrix.mul_add, houter_mulVec _ _ _ hK0_ψ₁, houter_mulVec _ _ _ hK0_ψ₂, hUP, smul_add,
        smul_smul, mul_comm lam₀ ω]
    · change D.krausOp 1 * P_DFS = lam₁ • (U_DFS * P_DFS)
      rw [show P_DFS = Matrix.vecMulVec ψ₁ (star ψ₁) + Matrix.vecMulVec ψ₂ (star ψ₂) from rfl,
        Matrix.mul_add, houter_mulVec _ _ _ hK1_ψ₁, houter_mulVec _ _ _ hK1_ψ₂, hUP, smul_add,
        smul_smul, mul_comm lam₁ ω]
    · change D.krausOp 2 * P_DFS = (0 : ℂ) • (U_DFS * P_DFS)
      simp [hK2_zero]
  have hP_K_comm : ∀ e : Fin 3, P_DFS * D.krausOp e = D.krausOp e * P_DFS := by
    have hS_comm : ∀ s : ℤ, P_DFS * shiftMat L s = shiftMat L s * P_DFS := by
      intro s
      have hleft1 : shiftMat L s * Matrix.vecMulVec ψ₁ (star ψ₁) =
          Complex.exp (-Complex.I * ((-φ + Real.pi / 2 : ℝ) : ℂ) * (s : ℂ)) •
            Matrix.vecMulVec ψ₁ (star ψ₁) :=
        houter_mulVec (shiftMat L s) ψ₁ _ (hS_j s)
      have hleft2 : shiftMat L s * Matrix.vecMulVec ψ₂ (star ψ₂) =
          Complex.exp (-Complex.I * ((-φ - Real.pi / 2 : ℝ) : ℂ) * (s : ℂ)) •
            Matrix.vecMulVec ψ₂ (star ψ₂) :=
        houter_mulVec (shiftMat L s) ψ₂ _ (hS_k s)
      have hstar_exp : ∀ θ : ℝ,
          star (Complex.exp (-Complex.I * (θ : ℂ) * ((-s : ℤ) : ℂ))) =
            Complex.exp (-Complex.I * (θ : ℂ) * (s : ℂ)) := by
        intro θ
        rw [Complex.star_def, ← Complex.exp_conj]
        simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
        have hcs : (starRingEnd ℂ) ((-s : ℤ) : ℂ) = ((-s : ℤ) : ℂ) := by simp
        rw [hcs]
        congr 1; push_cast; ring
      have hright1 : Matrix.vecMulVec ψ₁ (star ψ₁) * shiftMat L s =
          shiftMat L s * Matrix.vecMulVec ψ₁ (star ψ₁) := by
        have h := congrArg Matrix.conjTranspose
          (houter_mulVec (shiftMat L (-s)) ψ₁ _ (hS_j (-s)))
        simp only [Matrix.conjTranspose_mul, houter_herm, shiftMat_conjTranspose, neg_neg,
          Matrix.conjTranspose_smul, hstar_exp] at h
        rw [h, hleft1]
      have hright2 : Matrix.vecMulVec ψ₂ (star ψ₂) * shiftMat L s =
          shiftMat L s * Matrix.vecMulVec ψ₂ (star ψ₂) := by
        have h := congrArg Matrix.conjTranspose
          (houter_mulVec (shiftMat L (-s)) ψ₂ _ (hS_k (-s)))
        simp only [Matrix.conjTranspose_mul, houter_herm, shiftMat_conjTranspose, neg_neg,
          Matrix.conjTranspose_smul, hstar_exp] at h
        rw [h, hleft2]
      simp only [P_DFS, Matrix.add_mul, Matrix.mul_add, hright1, hright2]
    intro e
    simp only [ZGradedDilation.krausOp]
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hS_comm b.toInt]
  have hP_UP : P_DFS * (U_DFS * P_DFS) = U_DFS * P_DFS := by
    rw [hUP]
    simp only [P_DFS, Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, hP1, hP12, hP21, hP2]
    simp only [smul_zero, add_zero, zero_add]
  refine ⟨hP_herm, hP_idem, hP_trace, hU_unit, ?_⟩
  intro ρ hρ
  exact dfs_unitary_subspace_channel P_DFS U_DFS D.krausOp
    (fun e => match e with | 0 => lam₀ | 1 => lam₁ | 2 => 0)
    hP_herm hP_idem hU_unit hKP hP_K_comm hP_UP hlam_norm rfl ρ hρ

end Corollary3RegimeBDFS

/-! ### 9. Mixed-State Petz Recovery Fidelity -/

section MixedStatePetz

open scoped ComplexOrder

/-- A finite-dimensional density matrix: positive semidefinite and unit trace. -/
def IsDensityMatrix {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- General Kraus quantum channel `E(ρ) = ∑ e, K_e ρ K_eᴴ`. -/
def krausChannel {α E : Type*} [Fintype α] [Fintype E]
    (K : E → Matrix α α ℂ) (ρ : Matrix α α ℂ) : Matrix α α ℂ :=
  ∑ e : E, K e * ρ * (K e)ᴴ

/-- Adjoint Kraus map `Eᴴ(σ) = ∑ e, K_eᴴ σ K_e`. -/
def krausDual {α E : Type*} [Fintype α] [Fintype E]
    (K : E → Matrix α α ℂ) (σ : Matrix α α ℂ) : Matrix α α ℂ :=
  ∑ e : E, (K e)ᴴ * σ * K e

/-- General mixed-state Petz recovery channel:
    `R_σ(τ) = ∑ e, σ^{1/2} K_eᴴ E(σ)^{-1/2} τ E(σ)^{-1/2} K_e σ^{1/2}`. -/
def petzRecovery {α E : Type*} [Fintype α] [Fintype E]
    (K : E → Matrix α α ℂ) (σ_sqrt E_σ_inv_sqrt : Matrix α α ℂ)
    (τ : Matrix α α ℂ) : Matrix α α ℂ :=
  ∑ e : E, σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * τ * E_σ_inv_sqrt * K e * σ_sqrt

/-- Positive semidefinite matrix square root witness `S ≥ 0`, `S^2 = A`. -/
def IsMatrixSqrt {α : Type*} [Fintype α] [DecidableEq α] (A S : Matrix α α ℂ) : Prop :=
  S.PosSemidef ∧ S * S = A

theorem petzRecovery_posSemidef {α E : Type*} [Fintype α] [DecidableEq α] [Fintype E]
    (K : E → Matrix α α ℂ) {σ_sqrt E_σ_inv_sqrt τ : Matrix α α ℂ}
    (hτ : τ.PosSemidef) (hσ : σ_sqrt.IsHermitian) (hEσ : E_σ_inv_sqrt.IsHermitian) :
    (petzRecovery K σ_sqrt E_σ_inv_sqrt τ).PosSemidef := by
  refine Matrix.posSemidef_sum Finset.univ fun e _ => ?_
  let B : Matrix α α ℂ := σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt
  have hB_adj : Bᴴ = E_σ_inv_sqrt * K e * σ_sqrt := by
    simp only [B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hσ.eq, hEσ.eq,
      Matrix.mul_assoc]
  have hterm : σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * τ * E_σ_inv_sqrt * K e * σ_sqrt =
      B * τ * Bᴴ := by
    rw [hB_adj]; simp only [B, Matrix.mul_assoc]
  rw [hterm]
  exact hτ.mul_mul_conjTranspose_same B

theorem petzRecovery_trace_preserve {α E : Type*} [Fintype α] [DecidableEq α] [Fintype E]
    (K : E → Matrix α α ℂ) {σ σ_sqrt E_σ_inv_sqrt : Matrix α α ℂ}
    (hσ_sq : σ_sqrt * σ_sqrt = σ)
    (hEσ_inv : E_σ_inv_sqrt * krausChannel K σ * E_σ_inv_sqrt = 1)
    (τ : Matrix α α ℂ) :
    (petzRecovery K σ_sqrt E_σ_inv_sqrt τ).trace = τ.trace := by
  simp only [petzRecovery, Matrix.trace_sum]
  have hterm : ∀ e : E,
      (σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * τ * E_σ_inv_sqrt * K e * σ_sqrt).trace =
        (E_σ_inv_sqrt * (K e * σ * (K e)ᴴ) * E_σ_inv_sqrt * τ).trace := by
    intro e
    calc (σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * τ * E_σ_inv_sqrt * K e * σ_sqrt).trace
        = ((σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * τ) * (E_σ_inv_sqrt * K e * σ_sqrt)).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((E_σ_inv_sqrt * K e * σ_sqrt) * (σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * τ)).trace :=
            Matrix.trace_mul_comm _ _
      _ = (E_σ_inv_sqrt * K e * (σ_sqrt * σ_sqrt) * (K e)ᴴ * E_σ_inv_sqrt * τ).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((E_σ_inv_sqrt * (K e * σ * (K e)ᴴ) * E_σ_inv_sqrt) * τ).trace := by
            rw [hσ_sq]; simp only [Matrix.mul_assoc]
  simp_rw [hterm]
  rw [← Matrix.trace_sum, ← Finset.sum_mul]
  have hsum : (∑ e : E, E_σ_inv_sqrt * (K e * σ * (K e)ᴴ) * E_σ_inv_sqrt) =
      E_σ_inv_sqrt * krausChannel K σ * E_σ_inv_sqrt := by
    simp only [krausChannel, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [hsum, hEσ_inv, Matrix.one_mul]

theorem petzRecovery_preserves_densityMatrix {α E : Type*} [Fintype α] [DecidableEq α] [Fintype E]
    (K : E → Matrix α α ℂ) {σ σ_sqrt E_σ_inv_sqrt τ : Matrix α α ℂ}
    (hτ : IsDensityMatrix τ) (hσ : σ_sqrt.IsHermitian) (hEσ : E_σ_inv_sqrt.IsHermitian)
    (hσ_sq : σ_sqrt * σ_sqrt = σ)
    (hEσ_inv : E_σ_inv_sqrt * krausChannel K σ * E_σ_inv_sqrt = 1) :
    IsDensityMatrix (petzRecovery K σ_sqrt E_σ_inv_sqrt τ) :=
  ⟨petzRecovery_posSemidef K hτ.1 hσ hEσ, (petzRecovery_trace_preserve K hσ_sq hEσ_inv τ).trans hτ.2⟩

theorem petzRecovery_unital_maximally_mixed {α E : Type*} [Fintype α] [DecidableEq α] [Fintype E]
    (K : E → Matrix α α ℂ) {d : ℝ} (hd : 0 < d) (τ : Matrix α α ℂ) :
    petzRecovery K ((1 / (Real.sqrt d : ℂ)) • 1) ((Real.sqrt d : ℂ) • 1) τ =
      krausDual K τ := by
  have hsqrt_ne : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hd).ne'
  simp only [petzRecovery, krausDual]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul]
  have hc : (1 / (Real.sqrt d : ℂ)) * (Real.sqrt d : ℂ) * (Real.sqrt d : ℂ) *
      (1 / (Real.sqrt d : ℂ)) = 1 := by
    field_simp [hsqrt_ne]
  have hc' : (1 / (Real.sqrt d : ℂ)) * ((Real.sqrt d : ℂ) * ((Real.sqrt d : ℂ) *
      (1 / (Real.sqrt d : ℂ)))) = 1 := by
    field_simp [hsqrt_ne]
  rw [hc', one_smul]

/-- **Exact Mixed-State Petz Recovery on an Invariant Unitary Subspace (Knill-Laflamme / DFS):** -/
theorem petzRecovery_exact_on_unitary_subspace
    {α E : Type*} [Fintype α] [DecidableEq α] [Fintype E]
    (K : E → Matrix α α ℂ) (P U σ_sqrt E_σ_inv_sqrt : Matrix α α ℂ)
    (lam_e : E → ℂ)
    (hP_herm : Pᴴ = P) (hP_idem : P * P = P)
    (hU : Uᴴ * U = 1)
    (hKP : ∀ e : E, K e * P = lam_e e • (U * P))
    (hPK : ∀ e : E, P * K e = K e * P)
    (hlam_norm : (∑ e : E, star (lam_e e) * lam_e e) = 1)
    (hσ_herm : σ_sqrt.IsHermitian) (hEσ_herm : E_σ_inv_sqrt.IsHermitian)
    (hσ_commP : P * σ_sqrt = σ_sqrt * P)
    (hEσ_commP : P * E_σ_inv_sqrt = E_σ_inv_sqrt * P)
    (hσ_commU : σ_sqrt * (P * Uᴴ * P) = (P * Uᴴ * P) * σ_sqrt)
    (hEσ_σ_P : E_σ_inv_sqrt * σ_sqrt * P = P)
    (hσ_Eσ_P : P * σ_sqrt * E_σ_inv_sqrt = P)
    (ρ : Matrix α α ℂ) (hρ : P * ρ * P = ρ) :
    petzRecovery K σ_sqrt E_σ_inv_sqrt (krausChannel K ρ) = ρ := by
  have hPK_adj : ∀ e : E, P * (K e)ᴴ = star (lam_e e) • (P * Uᴴ) := by
    intro e
    have h := congrArg Matrix.conjTranspose (hKP e)
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hP_herm] using h
  have hch : krausChannel K ρ = U * ρ * Uᴴ := by
    conv_lhs => rw [← hρ]
    simp only [krausChannel]
    have ht : ∀ e : E, K e * (P * ρ * P) * (K e)ᴴ = (K e * P) * ρ * (P * (K e)ᴴ) := by
      intro e; simp only [Matrix.mul_assoc]
    simp_rw [ht, hKP, hPK_adj]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.sum_smul]
    rw [hlam_norm, one_smul]
    calc (U * P) * ρ * (P * Uᴴ) = U * (P * ρ * P) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * ρ * Uᴴ := by rw [hρ]
  have hK_adj_P : ∀ e : E, (K e)ᴴ * P = P * (K e)ᴴ := by
    intro e
    have h := congrArg Matrix.conjTranspose (hPK e)
    simpa only [Matrix.conjTranspose_mul, hP_herm] using h
  have hP_Kadj_Eσ : ∀ e : E, σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * (U * P) =
      star (lam_e e) • P := by
    intro e
    have hPUP : P * (K e)ᴴ * (U * P) = star (lam_e e) • P := by
      calc P * (K e)ᴴ * (U * P)
          = (P * (K e)ᴴ) * (U * P) := by simp only [Matrix.mul_assoc]
        _ = (star (lam_e e) • (P * Uᴴ)) * (U * P) := by rw [hPK_adj e]
        _ = star (lam_e e) • (P * (Uᴴ * U) * P) := by
            rw [Matrix.smul_mul]; simp only [Matrix.mul_assoc]
        _ = star (lam_e e) • P := by rw [hU, Matrix.mul_one, hP_idem]
    have hcomm_up : P * U * P = U * P := by
      have hex : ∃ e₀ : E, lam_e e₀ ≠ 0 := by
        by_contra hnone
        push_neg at hnone
        have hz : (∑ e : E, star (lam_e e) * lam_e e) = 0 :=
          Finset.sum_eq_zero fun e _ => by simp [hnone e]
        rw [hz] at hlam_norm
        exact zero_ne_one hlam_norm
      rcases hex with ⟨e₀, he₀⟩
      have h1 : lam_e e₀ • (P * (U * P)) = lam_e e₀ • (U * P) := by
        calc lam_e e₀ • (P * (U * P))
            = P * (lam_e e₀ • (U * P)) := by rw [Matrix.mul_smul]
          _ = P * (K e₀ * P) := by rw [← hKP e₀]
          _ = (P * K e₀) * P := by simp only [Matrix.mul_assoc]
          _ = (K e₀ * P) * P := by rw [hPK e₀]
          _ = K e₀ * (P * P) := by simp only [Matrix.mul_assoc]
          _ = K e₀ * P := by rw [hP_idem]
          _ = lam_e e₀ • (U * P) := hKP e₀
      rw [← Matrix.mul_assoc] at h1
      exact smul_right_injective (Matrix α α ℂ) he₀ h1
    have hP_UP_adj : P * Uᴴ * P = P * Uᴴ := by
      have h := congrArg Matrix.conjTranspose hcomm_up
      simpa [Matrix.conjTranspose_mul, hP_herm, Matrix.mul_assoc] using h
    calc σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * (U * P)
        = σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * (P * U * P) := by rw [hcomm_up]
      _ = σ_sqrt * (K e)ᴴ * (E_σ_inv_sqrt * P) * (U * P) := by simp only [Matrix.mul_assoc]
      _ = σ_sqrt * ((K e)ᴴ * P) * E_σ_inv_sqrt * (U * P) := by
          rw [← hEσ_commP]; simp only [Matrix.mul_assoc]
      _ = σ_sqrt * (P * (K e)ᴴ) * E_σ_inv_sqrt * (U * P) := by rw [hK_adj_P e]
      _ = (σ_sqrt * P) * (star (lam_e e) • (P * Uᴴ)) * E_σ_inv_sqrt * (U * P) := by
          have h1 : P * (K e)ᴴ = P * (P * (K e)ᴴ) := by
            rw [← Matrix.mul_assoc, hP_idem]
          rw [h1, hPK_adj e]
          simp only [Matrix.mul_assoc]
      _ = star (lam_e e) • (σ_sqrt * (P * Uᴴ) * E_σ_inv_sqrt * (U * P)) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          congr 1
          rw [Matrix.mul_assoc σ_sqrt P (P * Uᴴ), ← Matrix.mul_assoc P P Uᴴ, hP_idem]
      _ = star (lam_e e) • (σ_sqrt * (P * Uᴴ * P) * E_σ_inv_sqrt * (U * P)) := by
          rw [hP_UP_adj]
      _ = star (lam_e e) • ((P * Uᴴ * P) * σ_sqrt * E_σ_inv_sqrt * (U * P)) := by
          rw [hσ_commU]
      _ = star (lam_e e) • (P * Uᴴ * (P * σ_sqrt * E_σ_inv_sqrt) * (U * P)) := by
          simp only [Matrix.mul_assoc]
      _ = star (lam_e e) • (P * (Uᴴ * U) * P) := by
          rw [hσ_Eσ_P, hP_UP_adj]
          simp only [Matrix.mul_assoc]
      _ = star (lam_e e) • P := by rw [hU, Matrix.mul_one, hP_idem]
  have hPU_K_Eσ : ∀ e : E, (P * Uᴴ) * E_σ_inv_sqrt * K e * σ_sqrt = lam_e e • P := by
    intro e
    have h := congrArg Matrix.conjTranspose (hP_Kadj_Eσ e)
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, hP_herm, hσ_herm.eq, hEσ_herm.eq,
      star_star, Matrix.mul_assoc] using h
  rw [hch]
  conv_lhs => rw [← hρ]
  simp only [petzRecovery]
  have ht : ∀ e : E,
      σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * (U * (P * ρ * P) * Uᴴ) * E_σ_inv_sqrt * K e * σ_sqrt =
      (σ_sqrt * (K e)ᴴ * E_σ_inv_sqrt * (U * P)) * ρ * ((P * Uᴴ) * E_σ_inv_sqrt * K e * σ_sqrt) := by
    intro e; simp only [Matrix.mul_assoc]
  simp_rw [ht, hP_Kadj_Eσ, hPU_K_Eσ]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Finset.sum_smul]
  have hlam_norm' : (∑ e : E, lam_e e * star (lam_e e)) = 1 := by
    simpa only [mul_comm] using hlam_norm
  rw [hlam_norm', one_smul, hρ]

/-- **Isometric Conjugation of PSD Matrix Square Root:** -/
theorem isMatrixSqrt_conj_isometry {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {A S : Matrix α α ℂ} (W : Matrix β α ℂ) (hW : Wᴴ * W = 1)
    (hS : IsMatrixSqrt A S) :
    IsMatrixSqrt (W * A * Wᴴ) (W * S * Wᴴ) := by
  refine ⟨hS.1.mul_mul_conjTranspose_same W, ?_⟩
  calc (W * S * Wᴴ) * (W * S * Wᴴ)
      = W * S * (Wᴴ * W) * S * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * (S * S) * Wᴴ := by rw [hW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = W * A * Wᴴ := by rw [hS.2]

/-- **Mixed-State Uhlmann Fidelity Invariance under Isometric Dilation `W` (`Wᴴ W = 1`):** -/
theorem uhlmann_fidelity_isometry_invariant {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (W : Matrix β α ℂ) (hW : Wᴴ * W = 1)
    {ρ τ S_ρ S_out : Matrix α α ℂ}
    (hSρ : IsMatrixSqrt ρ S_ρ)
    (hSout : IsMatrixSqrt (S_ρ * τ * S_ρ) S_out) :
    IsMatrixSqrt (W * ρ * Wᴴ) (W * S_ρ * Wᴴ) ∧
    IsMatrixSqrt ((W * S_ρ * Wᴴ) * (W * τ * Wᴴ) * (W * S_ρ * Wᴴ)) (W * S_out * Wᴴ) ∧
    (W * S_out * Wᴴ).trace = S_out.trace := by
  have h1 := isMatrixSqrt_conj_isometry W hW hSρ
  have h2_conj := isMatrixSqrt_conj_isometry W hW hSout
  have hmat : W * (S_ρ * τ * S_ρ) * Wᴴ =
      (W * S_ρ * Wᴴ) * (W * τ * Wᴴ) * (W * S_ρ * Wᴴ) := by
    symm
    calc (W * S_ρ * Wᴴ) * (W * τ * Wᴴ) * (W * S_ρ * Wᴴ)
        = W * S_ρ * (Wᴴ * W) * τ * (Wᴴ * W) * S_ρ * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = W * (S_ρ * τ * S_ρ) * Wᴴ := by
          rw [hW]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [hmat] at h2_conj
  have htr : (W * S_out * Wᴴ).trace = S_out.trace := by
    calc (W * S_out * Wᴴ).trace
        = (Wᴴ * (W * S_out)).trace := Matrix.trace_mul_comm _ _
      _ = ((Wᴴ * W) * S_out).trace := by simp only [Matrix.mul_assoc]
      _ = S_out.trace := by rw [hW, Matrix.one_mul]
  exact ⟨h1, h2_conj, htr⟩

/-- **Exact Recovery Implies Mixed-State Uhlmann Fidelity `F = 1`:** -/
theorem uhlmann_fidelity_eq_one_of_exact_recovery {α : Type*} [Fintype α] [DecidableEq α]
    {ρ rec_ρ S_ρ : Matrix α α ℂ}
    (hρ : IsDensityMatrix ρ) (hrec : rec_ρ = ρ) (hS : IsMatrixSqrt ρ S_ρ) :
    IsMatrixSqrt (S_ρ * rec_ρ * S_ρ) ρ ∧ ρ.trace = 1 := by
  refine ⟨⟨hρ.1, ?_⟩, hρ.2⟩
  rw [hrec]
  calc ρ * ρ = (S_ρ * S_ρ) * (S_ρ * S_ρ) := by rw [hS.2]
    _ = S_ρ * (S_ρ * S_ρ) * S_ρ := by simp only [Matrix.mul_assoc]
    _ = S_ρ * ρ * S_ρ := by rw [hS.2]

/-- **Regime B 2D DFS Mixed-State Petz Recovery Fidelity `F = 1`:**
    For any mixed density matrix `ρ` supported in the Regime B 2D DFS (`P_DFS ρ P_DFS = ρ`),
    the unital Petz map recovers `ρ` exactly (`D.dualChannel (D.channel ρ) = ρ`)
    and achieves exact Uhlmann root-fidelity `Tr √(√ρ R(E(ρ)) √ρ) = Tr(ρ) = 1`. -/
theorem cor3_regimeB_mixed_dfs_petz_fidelity_one (L : ℕ) [NeZero L] (hL : 5 ≤ L) (hL2 : 2 ∣ L)
    (r : ℤ) (p : ℝ) (hp : 0 < p) (h2p : 2 * p ≤ 1) :
    let φ : ℝ := Real.pi / 2 + 2 * Real.pi * (r : ℝ) / (L : ℝ)
    let D := regimeBDilation L p φ hp h2p
    let j : ℤ := -r
    let k : ℤ := -r - ((L / 2 : ℕ) : ℤ)
    let ψ₁ := blochVec L j
    let ψ₂ := blochVec L k
    let P_DFS : Matrix (ZMod L) (ZMod L) ℂ :=
      Matrix.vecMulVec ψ₁ (star ψ₁) + Matrix.vecMulVec ψ₂ (star ψ₂)
    ∀ (ρ S_ρ : Matrix (ZMod L) (ZMod L) ℂ),
      IsDensityMatrix ρ → P_DFS * ρ * P_DFS = ρ → IsMatrixSqrt ρ S_ρ →
      D.dualChannel (D.channel ρ) = ρ ∧
      IsMatrixSqrt (S_ρ * D.dualChannel (D.channel ρ) * S_ρ) ρ ∧
      ρ.trace = 1 := by
  intro φ D j k ψ₁ ψ₂ P_DFS ρ S_ρ hρ hsupp hS
  have hdfs := cor3_regimeB_2d_dfs L hL hL2 r p hp h2p
  have hrec : D.dualChannel (D.channel ρ) = ρ := (hdfs.2.2.2.2 ρ hsupp).2.2
  have hfid := uhlmann_fidelity_eq_one_of_exact_recovery hρ hrec hS
  exact ⟨hrec, hfid.1, hfid.2⟩

end MixedStatePetz

end Setspace.W1B

/-! ### Axiom Verification -/
-- Original 15 Phase 2 theorems:
#print axioms Setspace.W1B.ZGradedDilation.theorem1_orthogonal_sector_vanishing
#print axioms Setspace.W1B.ZGradedDilation.theorem1_stinespring_isometry_iff_general
#print axioms Setspace.W1B.ZGradedDilation.theorem1_stinespring_isometry_iff
#print axioms Setspace.W1B.ZGradedDilation.theorem2_branch_vectors_linearIndependent
#print axioms Setspace.W1B.ZGradedDilation.theorem2_gram_rank_ge_two
#print axioms Setspace.W1B.ZGradedDilation.theorem2_no_single_unitary_kraus
#print axioms Setspace.W1B.ZGradedDilation.theorem3_algebraic_fidelity_lower_bound
#print axioms Setspace.W1B.ZGradedDilation.theorem3_petz_fidelity_formula
#print axioms Setspace.W1B.ZGradedDilation.theorem3_petz_irreversibility
#print axioms Setspace.W1B.theorem4_coherent_generator_trace_zero
#print axioms Setspace.W1B.theorem4_coherent_generator_conjTranspose
#print axioms Setspace.W1B.theorem4_coherent_generator_preserves_hermitian
#print axioms Setspace.W1B.ZGradedDilation.theorem4_effectiveHam_hermitian
#print axioms Setspace.W1B.ZGradedDilation.theorem4_w1b_channel_decomposition
#print axioms Setspace.W1B.ZGradedDilation.theorem4_unconditional_unitality

-- Phase 3 Track 2 extensions:
#print axioms Setspace.W1B.g2_deltaD_nonneg
#print axioms Setspace.W1B.g2_deltaD_strictAnti
#print axioms Setspace.W1B.g2_deltaD_add_closure
#print axioms Setspace.W1B.g2_omegaVol_pos
#print axioms Setspace.W1B.g2_omegaVol_mul_closure
#print axioms Setspace.W1B.g2_omegaVol_ratio
#print axioms Setspace.W1B.g2_setspace_regimeA_weights
#print axioms Setspace.W1B.g2_gauge_intertwining_shift
#print axioms Setspace.W1B.g2_intertwining_comp
#print axioms Setspace.W1B.g2_interior_position_commutator
#print axioms Setspace.W1B.ZGradedDilation.g2_gaugeTwist_krausOp
#print axioms Setspace.W1B.ZGradedDilation.g2_gaugeTwist_channel_covariant
#print axioms Setspace.W1B.ZGradedDilation.g2_gaugeTwist_isometry_iff
#print axioms Setspace.W1B.ZGradedDilation.g2_gaugeTwist_gram_purity_invariant
#print axioms Setspace.W1B.ZGradedDilation.g2_channel_shift_equivariant
#print axioms Setspace.W1B.cor1_pwCharge_step_invariant
#print axioms Setspace.W1B.cor1_pwCharge_path_conserved
#print axioms Setspace.W1B.cor1_pwSetspace_specialization
#print axioms Setspace.W1B.cor1_pwBranchShift_commutes_proj
#print axioms Setspace.W1B.ZGradedDilation.cor1_pwChannel_cptp
#print axioms Setspace.W1B.ZGradedDilation.cor1_pwChannel_preserves_charge_proj
#print axioms Setspace.W1B.cor2_glauber_ratio
#print axioms Setspace.W1B.cor2_crooks_step_log_ratio
#print axioms Setspace.W1B.cor2_boundary_crooks_telescoping
#print axioms Setspace.W1B.cor2_setspace_boundary_crooks
#print axioms Setspace.W1B.cor2_integral_fluctuation_theorem
#print axioms Setspace.W1B.ZGradedDilation.cor2_channel_site_transition_prob
#print axioms Setspace.W1B.ZGradedDilation.cor2_petz_dual_transition_reciprocity
#print axioms Setspace.W1B.ZGradedDilation.cor2_petz_detailed_balance_log_ratio
#print axioms Setspace.W1B.regimeBDilation_isometry
#print axioms Setspace.W1B.cor3_dfs_lattice_quantization_iff
#print axioms Setspace.W1B.cor3_dfs_phi_zero_four_dvd_iff
#print axioms Setspace.W1B.cor3_regimeB_2d_dfs
#print axioms Setspace.W1B.petzRecovery_posSemidef
#print axioms Setspace.W1B.petzRecovery_trace_preserve
#print axioms Setspace.W1B.petzRecovery_preserves_densityMatrix
#print axioms Setspace.W1B.petzRecovery_unital_maximally_mixed
#print axioms Setspace.W1B.petzRecovery_exact_on_unitary_subspace
#print axioms Setspace.W1B.isMatrixSqrt_conj_isometry
#print axioms Setspace.W1B.uhlmann_fidelity_isometry_invariant
#print axioms Setspace.W1B.uhlmann_fidelity_eq_one_of_exact_recovery
#print axioms Setspace.W1B.cor3_regimeB_mixed_dfs_petz_fidelity_one
