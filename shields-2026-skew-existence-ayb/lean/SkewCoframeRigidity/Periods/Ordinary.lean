/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/Ordinary.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Coframe.Algebra
import SkewCoframeRigidity.Periods.WeightInjective

/-!
# The ordinary ring and weighted homogeneity of Jacobi–Trudi determinants

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`, the weight argument).

The ordinary ring is `ℚ[h₁, …, h_M]` with the letters `h₀ = 1`, `h_k = X_{k-1}` for `1 ≤ k ≤ M` and
`h_k = 0` for `k > M`; the variable `h_k` has weight `k`.  A Jacobi–Trudi determinant
`det (h_{r_i - c_j})` is weighted homogeneous of weight `∑ r - ∑ c` (when this is not negative;
otherwise it vanishes).

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCoframeRigidity.Coframe MvPolynomial

/-- The ordinary ring `ℚ[h₁, …, h_M]`. -/
abbrev OrdRing (M : ℕ) : Type := MvPolynomial (Fin M) ℚ

/-- The ordinary letters: `h₀ = 1`, `h_k` the variable of index `k - 1` for `1 ≤ k ≤ M`, and
`h_k = 0` above `M`. -/
noncomputable def ordLetters (M : ℕ) (k : ℕ) : OrdRing M :=
  if h0 : k = 0 then 1 else if hk : k ≤ M then X ⟨k - 1, by omega⟩ else 0

/-- The weight of the variable `h_k` is `k`. -/
def ordWeight (M : ℕ) : Fin M → ℕ := fun i => i.val + 1

theorem ordLetters_zero (M : ℕ) : ordLetters M 0 = 1 := by simp [ordLetters]

theorem ordLetters_of_le {M k : ℕ} (h0 : 1 ≤ k) (hk : k ≤ M) :
    ordLetters M k = X ⟨k - 1, by omega⟩ := by
  simp [ordLetters, show k ≠ 0 by omega, hk]

theorem ordLetters_of_gt {M k : ℕ} (hk : M < k) : ordLetters M k = 0 := by
  simp [ordLetters, show k ≠ 0 by omega, show ¬ k ≤ M by omega]

theorem isWeightedHomogeneous_ordLetters (M k : ℕ) :
    (ordLetters M k).IsWeightedHomogeneous (ordWeight M) k := by
  by_cases h0 : k = 0
  · subst h0; rw [ordLetters_zero]; exact isWeightedHomogeneous_one _ _
  by_cases hk : k ≤ M
  · rw [ordLetters_of_le (by omega) hk]
    have := isWeightedHomogeneous_X ℚ (ordWeight M) (⟨k - 1, by omega⟩ : Fin M)
    simpa [ordWeight, show k - 1 + 1 = k by omega] using this
  · rw [ordLetters_of_gt (by omega)]; exact isWeightedHomogeneous_zero _ _ _

theorem isWeightedHomogeneous_letterOf (M : ℕ) (e : ℤ) :
    (letterOf (ordLetters M) e).IsWeightedHomogeneous (ordWeight M) e.toNat := by
  by_cases he : e < 0
  · simp [letterOf, he]; exact isWeightedHomogeneous_zero _ _ _
  · simp only [letterOf, he, ite_false]
    exact isWeightedHomogeneous_ordLetters M _

/-- The Jacobi–Trudi matrix `(h_{r_i - c_j})` of the ordinary letters. -/
noncomputable def jtMatrix (M : ℕ) {n : ℕ} (r c : Fin n → ℤ) : Matrix (Fin n) (Fin n) (OrdRing M) :=
  Matrix.of fun i j => letterOf (ordLetters M) (r i - c j)

/-- A Jacobi–Trudi determinant is weighted homogeneous of weight `∑ r - ∑ c`. -/
theorem isWeightedHomogeneous_det_jtMatrix (M : ℕ) {n : ℕ} (r c : Fin n → ℤ) :
    (jtMatrix M r c).det.IsWeightedHomogeneous (ordWeight M) ((∑ i, r i) - ∑ j, c j).toNat := by
  rw [Matrix.det_apply]
  refine IsWeightedHomogeneous.sum _ _ _ fun σ _ => ?_
  have hterm : (∏ i, jtMatrix M r c (σ i) i).IsWeightedHomogeneous (ordWeight M)
      ((∑ i, r i) - ∑ j, c j).toNat := by
    by_cases hneg : ∃ i, r (σ i) - c i < 0
    · obtain ⟨i, hi⟩ := hneg
      have : jtMatrix M r c (σ i) i = 0 := by
        rw [jtMatrix, Matrix.of_apply]; exact SkewCoframeRigidity.Coframe.letterOf_of_neg _ hi
      rw [Finset.prod_eq_zero (f := fun i => jtMatrix M r c (σ i) i) (Finset.mem_univ i) this]
      exact isWeightedHomogeneous_zero _ _ _
    · simp only [not_exists, not_lt] at hneg
      have hprod := IsWeightedHomogeneous.prod (Finset.univ : Finset (Fin n))
        (fun i => jtMatrix M r c (σ i) i) (fun i => (r (σ i) - c i).toNat)
        (fun i _ => isWeightedHomogeneous_letterOf M _)
      have hsum : ∑ i, (r (σ i) - c i).toNat = ((∑ i, r i) - ∑ j, c j).toNat := by
        have h1 : ∑ i, r (σ i) = ∑ i, r i := Equiv.sum_comp σ r
        have h2 : (((∑ i, (r (σ i) - c i).toNat : ℕ)) : ℤ) = (∑ i, r i) - ∑ j, c j := by
          push_cast
          rw [Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (hneg i), Finset.sum_sub_distrib, h1]
        have h3 : 0 ≤ (∑ i, r i) - ∑ j, c j := by rw [← h2]; positivity
        omega
      rwa [hsum] at hprod
  rw [Units.smul_def]
  exact (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1
    (zsmul_mem ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2 hterm) _)
