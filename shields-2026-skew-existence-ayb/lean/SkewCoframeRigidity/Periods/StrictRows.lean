/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/StrictRows.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Coframe.Defs
import SkewCoframeRigidity.Periods.Ordinary

/-!
# Strict row replacements and the row polynomials `D_t`

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`, the definitions of `R_D(a,u)` and `D_t(T)`).

For `a, u ≥ 0`, `R_D(a,u)` is the ordinary determinant of the Jacobi–Trudi matrix of `D` with the
row `x = M - u` replaced in place by the whole row `(h_{a-y})_{y ∈ Y_D}`; it is zero when
`x ∉ X_D`.  The row polynomial is `D_t(T) = ∑_{a+u=t} (R_B(a,u) - R_A(a,u)) T^a`.  Each `R_D(a,u)`
is weighted homogeneous of weight `n - (M - a - u)`, where `n = ∑ X_D - ∑ Y_D` is the occupied
weight.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCoframeRigidity.Coframe SkewCofactorIndependence MvPolynomial Polynomial

/-- The occupied weight `∑ X_D - ∑ Y_D` of a diagram, as an integer. -/
def occupiedWeight {n : ℕ} (D : BetaDiagram n) : ℤ := (∑ i, D.row i) - ∑ j, D.col j

/-- `R_D(a,u)`: the ordinary determinant of the Jacobi–Trudi matrix of `D` with the row
`x = M - u` replaced in place by `(h_{a-y})_{y ∈ Y_D}`, and zero when `x ∉ X_D`. -/
noncomputable def strictRep (M : ℕ) {n : ℕ} (D : BetaDiagram n) (a u : ℕ) : OrdRing M :=
  ∑ i, if D.row i = (M : ℤ) - u then
    (Matrix.updateRow (fullMatrixOf (ordLetters M) D) i
      (fun j => letterOf (ordLetters M) ((a : ℤ) - D.col j))).det
  else 0

/-- The row polynomial `D_t(T) = ∑_{a+u=t} (R_B(a,u) - R_A(a,u)) T^a`. -/
noncomputable def rowPoly (M : ℕ) {n : ℕ} (A B : BetaDiagram n) (t : ℕ) : (OrdRing M)[X] :=
  ∑ a ∈ Finset.range (t + 1),
    Polynomial.C (strictRep M B a (t - a) - strictRep M A a (t - a)) * Polynomial.X ^ a

theorem coeff_rowPoly (M : ℕ) {n : ℕ} (A B : BetaDiagram n) (t a : ℕ) :
    (rowPoly M A B t).coeff a =
      if a ≤ t then strictRep M B a (t - a) - strictRep M A a (t - a) else 0 := by
  unfold rowPoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hat : a ≤ t
  · rw [if_pos hat, Finset.sum_eq_single a]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [if_neg hat]
    apply Finset.sum_eq_zero
    intro b hb
    have : b ≠ a := by have := Finset.mem_range.1 hb; omega
    simp [Ne.symm this]

theorem updateRow_fullMatrix_eq_jt (M : ℕ) {n : ℕ} (D : BetaDiagram n) (i : Fin n) (a : ℤ) :
    Matrix.updateRow (fullMatrixOf (ordLetters M) D) i
        (fun j => letterOf (ordLetters M) (a - D.col j)) =
      jtMatrix M (Function.update D.row i a) D.col := by
  ext i' j
  simp only [jtMatrix, fullMatrixOf, Matrix.of_apply]
  by_cases h : i' = i
  · subst h; simp
  · simp [Matrix.updateRow_ne h, Function.update_of_ne h]

/-- `R_D(a,u)` is weighted homogeneous of weight `n_D + a + u - M`. -/
theorem isWeightedHomogeneous_strictRep (M : ℕ) {n : ℕ} (D : BetaDiagram n) (a u : ℕ) :
    (strictRep M D a u).IsWeightedHomogeneous (ordWeight M)
      (occupiedWeight D + a + u - M).toNat := by
  unfold strictRep
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  by_cases hi : D.row i = (M : ℤ) - u
  · rw [if_pos hi, updateRow_fullMatrix_eq_jt]
    have := isWeightedHomogeneous_det_jtMatrix M (Function.update D.row i (a : ℤ)) D.col
    have h1 := Finset.sum_update_of_mem (Finset.mem_univ i) D.row (a : ℤ)
    have h2 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) D.row
    have hw : (∑ i', Function.update D.row i (a : ℤ) i') - ∑ j, D.col j =
        occupiedWeight D + a + u - M := by
      unfold occupiedWeight
      omega
    rwa [hw] at this
  · rw [if_neg hi]; exact isWeightedHomogeneous_zero _ _ _

theorem occupiedWeight_pos {n : ℕ} (D : BetaDiagram (n + 1)) : 0 < occupiedWeight D := by
  unfold occupiedWeight
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_pos (fun i _ => sub_pos.2 (D.row_nonempty i)) Finset.univ_nonempty

/-- Every coefficient of `D_t` is weighted homogeneous of weight `n + t - M`, when the two
diagrams have the same occupied weight `n`. -/
theorem coeff_rowPoly_mem (M : ℕ) {n : ℕ} {A B : BetaDiagram n}
    (hAB : occupiedWeight A = occupiedWeight B) (t a : ℕ) :
    (rowPoly M A B t).coeff a ∈
      MvPolynomial.weightedHomogeneousSubmodule ℚ (ordWeight M) (occupiedWeight A + t - M).toNat := by
  rw [coeff_rowPoly]
  split_ifs with hat
  · refine sub_mem ?_ ?_
    · rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      have := isWeightedHomogeneous_strictRep M B a (t - a)
      rwa [show occupiedWeight B + (a : ℤ) + ((t - a : ℕ) : ℤ) - M = occupiedWeight A + t - M by
        rw [← hAB]; omega] at this
    · rw [MvPolynomial.mem_weightedHomogeneousSubmodule]
      have := isWeightedHomogeneous_strictRep M A a (t - a)
      rwa [show occupiedWeight A + (a : ℤ) + ((t - a : ℕ) : ℤ) - M = occupiedWeight A + t - M by
        omega] at this
  · exact zero_mem _

end SkewCoframeRigidity.Periods
