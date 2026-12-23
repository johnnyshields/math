/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.ActivationProofs3Blocks
import SkewRibbonRecognition.Comparison.CurrentDegree

/-!
# The global scalar as a determinant

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` and
`ph:jacobi-current` (`sec:comparison`, `app:physical`): the global scalar
`𝒢_Q = (adj A · K_Q · adj A)_{ζ = 0, ξ = S}` is the determinant of `A` with its column of `ζ = 0`
replaced by `K_Q` applied to the column of `adj A` at `ξ = S`.  This is the form in which `𝒢_Q`
meets the block structure of the matrix of `E` (`ordinary_source_blocks`): a Laplace expansion of the
replaced column along the vanishing blocks, and the Schur complement against the mark block, both
act on this determinant.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

/-- `(adj A · K · adj A)_{i j}` is the determinant of `A` with column `i` replaced by
`K · (adj A)_{·, j}`. -/
theorem adjugate_mul_mul_adjugate_apply {R m : Type*} [CommRing R] [DecidableEq m] [Fintype m]
    (A K : Matrix m m R) (i j : m) :
    (adjugate A * K * adjugate A) i j = (A.updateCol i (K *ᵥ fun x => adjugate A x j)).det := by
  rw [← cramer_apply, cramer_eq_adjugate_mulVec]
  simp only [mul_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

/-- The global scalar of a profile as a column-replaced determinant. -/
theorem globalScalar_eq_det_updateCol {n : ℕ} (P : Profile n) (Q : ℤ) :
    globalScalar P Q = ((jtMatrix P 0).updateCol (Fin.last n)
      (jtMatrix P Q *ᵥ fun x => adjugate (jtMatrix P 0) x 0)).det :=
  adjugate_mul_mul_adjugate_apply _ _ _ _

end SkewRibbonRecognition
