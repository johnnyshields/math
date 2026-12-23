-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CoframeOfNull.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CoframeOfNull.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CoframeOfNull.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.CapCoframe

/-!
# A null polynomial supported on the columns is the right coframe

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("The dense full
chart ... `G_Z/g_t = v_0 + R_2 K_{.,2r+v}/(w_0)_{2r+v}`"): the coefficients of the dense chart
denominator on the columns of `Z` solve the proper equations of `Z`, and the right coframe is the
unique such solution with constant term one.

For a normalized beta diagram `D` over letters `h` with invertible proper corner, a polynomial `g`
of the form `1 + ∑_j g_{c_j} z^{c_j}`, supported on the column positions `c_j`, whose coefficients
satisfy the proper row equations
`∑_j g_{c_j} h_{x_i - y_j} + h_{x_i} = 0`, is `coframeOf h D`.

* `coframeOf_eq_of_null`: the statement.
* `coeff_coframeOf_colPos`: the coefficient of the coframe at a column position.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe Polynomial
open scoped Matrix

variable {L : Type*} [Field L] {n : ℕ} (h : ℕ → L) (D : BetaDiagram (n + 1))

/-- The coefficient of `coframeOf` at the position of a column is the corresponding coordinate. -/
theorem coeff_coframeOf_colPos (j : Fin n) :
    (coframeOf h D).coeff (colPos D j) = coframeVecOf h D j := by
  rw [coeff_coframeOf]
  have hpos := colPos_pos D j
  simp only [show colPos D j ≠ 0 by omega, if_false, zero_add]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [if_neg]
    intro he
    exact hij (colPos_injective D he.symm)
  · simp

/-- **A null polynomial supported on the columns is the right coframe.** -/
theorem coframeOf_eq_of_null (hT : IsUnit (properMatrixOf h D).det) (g : L[X])
    (hg : g = 1 + ∑ j : Fin n, C (g.coeff (colPos D j)) * X ^ colPos D j)
    (hrow : ∀ i : Fin n, ∑ j : Fin n, g.coeff (colPos D j) *
        letterOf h (D.row i.succ - D.col j.castSucc) + topVecOf h D i = 0) :
    g = coframeOf h D := by
  have hvec : (fun j => g.coeff (colPos D j)) = coframeVecOf h D := by
    refine mulVec_injective_of_isUnit hT ?_
    rw [properMatrix_mulVec_coframeVecOf h D (isUnit_iff_ne_zero.mp hT)]
    ext i
    have := hrow i
    simp only [Matrix.mulVec, dotProduct, properMatrixOf, Matrix.of_apply, Pi.neg_apply]
    have e : ∑ j, letterOf h (D.row i.succ - D.col j.castSucc) * g.coeff (colPos D j) =
        ∑ j, g.coeff (colPos D j) * letterOf h (D.row i.succ - D.col j.castSucc) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e]
    linear_combination this
  unfold coframeOf
  conv_lhs => rw [hg]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [congrFun hvec j]

end SkewRibbonRecognition.Endpoints
