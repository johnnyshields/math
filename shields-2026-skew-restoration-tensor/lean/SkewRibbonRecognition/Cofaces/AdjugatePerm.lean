-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/AdjugatePerm.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/AdjugatePerm.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/AdjugatePerm.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The adjugate under a column permutation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: a permutation `e` of
the columns of a matrix `A` multiplies the entries of its adjugate by one global unit `ε` and
relabels the first index, `adj (A[·, e ·]) i j = ε · adj A (e i) j`.  The unit cancels in every ratio
of entries, so the coframe formulas of the labelled and the sorted matrix agree.

* `adjugate_submatrix_id_equiv`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- **A column permutation scales the adjugate by a global unit and relabels its rows.** -/
theorem adjugate_submatrix_id_equiv (A : Matrix n n K) (e : n ≃ n) :
    ∃ ε : K, ε ≠ 0 ∧ ∀ i j, (A.submatrix id e).adjugate i j = ε * A.adjugate (e i) j := by
  set P : Matrix n n K := Matrix.of fun k j => if k = e j then 1 else 0 with hP
  have hAP : A.submatrix id e = A * P := by
    ext i j
    simp [hP, mul_apply, submatrix_apply]
  have hPP : P * Pᵀ = 1 := by
    ext i j
    simp only [hP, mul_apply, transpose_apply, of_apply, one_apply]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, Finset.sum_eq_single (e.symm i)]
      · simp
      · intro x _ hx
        have : i ≠ e x := fun h => hx (by rw [h]; simp)
        simp [this]
      · simp
    · rw [if_neg hij]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h1 : i = e k
      · have : j ≠ e k := fun h2 => hij (h1.trans h2.symm)
        simp [h1, this]
      · simp [h1]
  have hdet : P.det ≠ 0 := by
    have := congrArg det hPP
    rw [det_mul, det_transpose, det_one] at this
    intro h0; rw [h0, zero_mul] at this; exact zero_ne_one this
  have hadjP : P.adjugate = P.det • Pᵀ := by
    have hu : IsUnit P.det := isUnit_iff_ne_zero.mpr hdet
    have hinv : P⁻¹ = Pᵀ := inv_eq_right_inv hPP
    calc P.adjugate = P.adjugate * (P * P⁻¹) := by rw [mul_nonsing_inv _ hu, mul_one]
      _ = P.det • P⁻¹ := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = P.det • Pᵀ := by rw [hinv]
  refine ⟨P.det, hdet, fun i j => ?_⟩
  rw [hAP, adjugate_mul_distrib, hadjP]
  simp [mul_apply, hP, transpose_apply, Matrix.smul_apply]

end SkewRibbonRecognition
