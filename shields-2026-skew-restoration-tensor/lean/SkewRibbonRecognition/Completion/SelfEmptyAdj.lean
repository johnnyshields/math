-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyAdj.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyAdj.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyAdj.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The adjugate of a rescaled matrix

Formalizes the normalization step of `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`,
"The empty finer": for `Z = η • (R T S)` with `R`, `S` invertible, the scalar
`K₀ = d η^{m-1} det R det S` satisfies `K₀ • (adj T R⁻¹) = d • (S adj Z)` and
`K₀ • (S⁻¹ adj T) = d • (adj Z R)`.  The powers of the port factors `ρ`, `σ` and the scalar `η`
drop out of the comparison.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {m F : Type*} [Fintype m] [DecidableEq m] [Field F]

theorem adjugate_eq_det_smul_inv_ne (A : Matrix m m F) (hA : A.det ≠ 0) :
    adjugate A = A.det • A⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hA, one_smul]

theorem adjugate_rescaled (R T S Z : Matrix m m F) (η : F) (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (hZ : Z = η • (R * T * S)) :
    adjugate Z = (η ^ (Fintype.card m - 1) * S.det * R.det) • (S⁻¹ * adjugate T * R⁻¹) := by
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr hR
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  rw [hZ, adjugate_smul, adjugate_mul_distrib, adjugate_mul_distrib,
    adjugate_eq_det_smul_inv_ne R hR, adjugate_eq_det_smul_inv_ne S hS]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
  congr 1
  ring

/-- **The left vector.**  `K₀ (adj T) R⁻¹ = d S (adj Z)`. -/
theorem K0_adj_left (R T S Z : Matrix m m F) (η d : F) (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (hZ : Z = η • (R * T * S)) :
    (d * η ^ (Fintype.card m - 1) * R.det * S.det) • (adjugate T * R⁻¹) =
      d • (S * adjugate Z) := by
  have hSu : IsUnit S.det := isUnit_iff_ne_zero.mpr hS
  have h1 : S * (S⁻¹ * adjugate T * R⁻¹) = adjugate T * R⁻¹ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv S hSu, Matrix.one_mul]
  rw [adjugate_rescaled R T S Z η hR hS hZ, Matrix.mul_smul, h1, smul_smul]
  congr 1
  ring

/-- **The right vector.**  `K₀ S⁻¹ (adj T) = d (adj Z) R`. -/
theorem K0_adj_right (R T S Z : Matrix m m F) (η d : F) (hR : R.det ≠ 0) (hS : S.det ≠ 0)
    (hZ : Z = η • (R * T * S)) :
    (d * η ^ (Fintype.card m - 1) * R.det * S.det) • (S⁻¹ * adjugate T) =
      d • (adjugate Z * R) := by
  have hRu : IsUnit R.det := isUnit_iff_ne_zero.mpr hR
  have h2 : (S⁻¹ * adjugate T * R⁻¹) * R = S⁻¹ * adjugate T := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul R hRu, Matrix.mul_one]
  rw [adjugate_rescaled R T S Z η hR hS hZ, Matrix.smul_mul, h2, smul_smul]
  congr 1
  ring

end SkewRibbonRecognition
