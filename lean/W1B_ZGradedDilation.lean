/-
Copyright (c) 2026 Micro-Frontier Lab.
inspired_by: "@WhatMatMeans"

W1B: Z-Graded Isometric Quantum Markov Dilation — Lean 4.36 Zero-`sorry` Formalization
======================================================================================

Provenance (Hard Rule #0):
  Setspace schematic originated by `@WhatMatMeans`
  (n = 2 N_CS, x_mu = (n_mu, d_mu), mu = n_mu + d_mu - 1, 2^d register).
  Formalizes the Blind-Critic narrowed core of W1B over `ZMod L` (L >= 5):
  - Theorem 1: Stinespring Isometry & Off-Diagonal Vanishing (M_{-+} = 0)
  - Theorem 2: Minimal Kraus/Gram Rank >= 2 & Single-Unitary Channel Impossibility
  - Theorem 3: Exact Irreversibility / Fidelity-Drop Lower Bound (1 - F^2 >= 2 p_+ p_- > 0)
  - Theorem 4: Hermitian Lamb-Shift / Coherent Commutator Generator & Unconditional Unitality
-/

import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Rank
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

end Setspace.W1B

/-! ### Axiom Verification -/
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
