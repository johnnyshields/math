-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionWeightTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionWeightTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionWeightTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionWeightDet

/-!
# Leading forms of a determinant

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "Moving pivots and their
weighted budget"): "at weight exactly `k`, every used entry must attain its cost".  With `ztop w k p`
the weighted homogeneous component of weight `k` (zero for `k < 0`), the leading form of a product
of polynomials of weights at most `k_i` is the product of the leading forms (`ztop_prod`), and, for
a matrix whose entry `(a, b)` has weight at most `ρ a - γ b`, the component of weight
`∑ ρ - ∑ γ` of the determinant is the determinant of the matrix of the entries' components of weight
`ρ a - γ b` (`ztop_det`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset

section top

variable {σ : Type*} {K : Type*} [CommRing K] {w : σ → ℕ}

/-- The weighted homogeneous component of integer weight `k`; zero for `k < 0`. -/
noncomputable def ztop (w : σ → ℕ) (k : ℤ) (p : MvPolynomial σ K) : MvPolynomial σ K :=
  if 0 ≤ k then weightedHomogeneousComponent w k.toNat p else 0

theorem coeff_ztop (k : ℤ) (p : MvPolynomial σ K) (d : σ →₀ ℕ) :
    (ztop w k p).coeff d = if (Finsupp.weight w d : ℤ) = k then p.coeff d else 0 := by
  classical
  unfold ztop
  by_cases hk : 0 ≤ k
  · rw [if_pos hk, coeff_weightedHomogeneousComponent]
    have : (Finsupp.weight w d = k.toNat) ↔ ((Finsupp.weight w d : ℤ) = k) := by omega
    simp only [this]
  · rw [if_neg hk]
    have : ¬ ((Finsupp.weight w d : ℤ) = k) := by omega
    simp [this]

theorem ztop_add (k : ℤ) (p q : MvPolynomial σ K) :
    ztop w k (p + q) = ztop w k p + ztop w k q := by
  ext d; simp only [coeff_ztop, MvPolynomial.coeff_add]; split_ifs <;> simp

theorem ztop_zero (k : ℤ) : ztop w k (0 : MvPolynomial σ K) = 0 := by
  ext d; simp [coeff_ztop]

theorem ztop_sum {ι : Type*} (s : Finset ι) (k : ℤ) (p : ι → MvPolynomial σ K) :
    ztop w k (∑ i ∈ s, p i) = ∑ i ∈ s, ztop w k (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ztop_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ztop_add, ih]

theorem ztop_intCast_mul (k : ℤ) (n : ℤ) (p : MvPolynomial σ K) :
    ztop w k ((n : MvPolynomial σ K) * p) = (n : MvPolynomial σ K) * ztop w k p := by
  have h1 : ∀ q : MvPolynomial σ K, (n : MvPolynomial σ K) * q = MvPolynomial.C (n : K) * q := by
    intro q; simp
  rw [h1, h1]
  ext d
  rw [coeff_ztop, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_ztop]
  split_ifs <;> simp

theorem ztop_mul {k l : ℤ} {p q : MvPolynomial σ K} (hp : ZDeg w k p) (hq : ZDeg w l q) :
    ztop w (k + l) (p * q) = ztop w k p * ztop w l q := by
  classical
  ext d
  rw [coeff_ztop, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  by_cases hd : (Finsupp.weight w d : ℤ) = k + l
  · rw [if_pos hd]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_ztop, coeff_ztop]
    have hw : (Finsupp.weight w x.1 : ℤ) + Finsupp.weight w x.2 = k + l := by
      rw [← hd, ← hx, map_add]; push_cast; ring
    by_cases h1 : p.coeff x.1 = 0
    · simp [h1]
    by_cases h2 : q.coeff x.2 = 0
    · simp [h2]
    have a1 := hp x.1 (MvPolynomial.mem_support_iff.2 h1)
    have a2 := hq x.2 (MvPolynomial.mem_support_iff.2 h2)
    rw [if_pos (by omega), if_pos (by omega)]
  · rw [if_neg hd]
    symm
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_ztop, coeff_ztop]
    by_cases h1 : (Finsupp.weight w x.1 : ℤ) = k
    · by_cases h2 : (Finsupp.weight w x.2 : ℤ) = l
      · exfalso; apply hd; rw [← hx, map_add]; push_cast; omega
      · simp [h2]
    · simp [h1]

theorem ztop_prod {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ K) (k : ι → ℤ)
    (h : ∀ i ∈ s, ZDeg w (k i) (p i)) :
    ztop w (∑ i ∈ s, k i) (∏ i ∈ s, p i) = ∏ i ∈ s, ztop w (k i) (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Finset.prod_empty]
    ext d
    rw [coeff_ztop, MvPolynomial.coeff_one]
    by_cases hd : d = 0
    · subst hd; simp
    · simp [Ne.symm hd]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    rw [ztop_mul (h a (Finset.mem_insert_self _ _)) (ZDeg.prod s p k
      fun i hi => h i (Finset.mem_insert_of_mem hi)), ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- **Leading form of a determinant.** -/
theorem ztop_det {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ K))
    (ρ γ : n → ℤ) (hM : ∀ a b, ZDeg w (ρ a - γ b) (M a b)) :
    ztop w (∑ a, ρ a - ∑ b, γ b) M.det =
      (Matrix.of fun a b => ztop w (ρ a - γ b) (M a b)).det := by
  rw [Matrix.det_apply, Matrix.det_apply, ztop_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have hs : ∑ i, (ρ (τ i) - γ i) = ∑ a, ρ a - ∑ b, γ b := by
    rw [Finset.sum_sub_distrib, Equiv.sum_comp τ ρ]
  have hz : ∀ P : MvPolynomial σ K, (Equiv.Perm.sign τ) • P =
      (((Equiv.Perm.sign τ : ℤˣ) : ℤ) : MvPolynomial σ K) * P := by
    intro P; rw [Units.smul_def, zsmul_eq_mul]
  rw [hz, hz, ztop_intCast_mul, ← hs, ztop_prod _ _ _ fun i _ => hM (τ i) i]
  simp

theorem ztop_one (k : ℤ) : ztop w k (1 : MvPolynomial σ K) = if k = 0 then 1 else 0 := by
  classical
  by_cases hk : k = 0
  · subst hk
    rw [if_pos rfl]
    ext d
    rw [coeff_ztop]
    by_cases hd : d = 0
    · subst hd; simp
    · have h1 : (1 : MvPolynomial σ K).coeff d = 0 := by
        rw [MvPolynomial.coeff_one]; simp [Ne.symm hd]
      rw [h1]; simp
  · rw [if_neg hk]
    ext d
    rw [coeff_ztop, MvPolynomial.coeff_one]
    by_cases hd : d = 0
    · subst hd; simp [Ne.symm hk]
    · simp [Ne.symm hd]

theorem ztop_X (k : ℤ) (i : σ) :
    ztop w k (MvPolynomial.X i : MvPolynomial σ K) =
      if (w i : ℤ) = k then MvPolynomial.X i else 0 := by
  classical
  ext d
  rw [coeff_ztop, MvPolynomial.coeff_X]
  by_cases hd : d = Finsupp.single i 1
  · subst hd; by_cases hk : (w i : ℤ) = k <;> simp [hk, Finsupp.weight_apply]
  · by_cases hk : (w i : ℤ) = k
    · simp [hk, hd, MvPolynomial.coeff_X, eq_comm]
    · simp [hk, hd, eq_comm]

end top

end SkewRibbonRecognition
