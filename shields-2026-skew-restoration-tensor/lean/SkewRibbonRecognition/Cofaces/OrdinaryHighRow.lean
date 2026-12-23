-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryHighRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryHighRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryHighRow.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import SkewRibbonRecognition.Comparison.LandingStageC2Zero

/-!
# The order-zero left record at a mark row is a ratio of two Jacobi--Trudi determinants

Formalizes the Cramer step of `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-zero`
("the coefficient read there is `[u]Λ_{r+b} = [u^0]L_b = ± det JT(X_W∖b, Y_W∖t) / det
JT(X_W∖s, Y_W∖t)`").

* `vecMul_inv_apply_eq_det_div`: over a field, for an invertible `D`, `(w D⁻¹)_β` is the determinant
  of `D` with row `β` replaced by `w`, divided by `det D`.
* `coeff_zero_leftRecord_eq_det_div`: the constant coefficient of the left record at the row `β` is
  the ratio of the Jacobi--Trudi determinant of the row list with `B₀ β` replaced by the contact `s`
  to that of the native list.

What remains for the nonvanishing at a mark row is the interlacing count of the replaced list.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] {k : ℕ}

/-- **Cramer for a row vector.**  For any `D`, the `β`-th entry of `w D⁻¹` is
`det (D with row β replaced by w) / det D`. -/
theorem vecMul_inv_apply_eq_det_div (D : Matrix (Fin k) (Fin k) K)
    (w : Fin k → K) (β : Fin k) :
    (Matrix.vecMul w D⁻¹) β = (D.updateRow β w).det / D.det := by
  have h1 : Matrix.vecMul w D⁻¹ = Matrix.mulVec (D⁻¹)ᵀ w := by
    rw [Matrix.mulVec_transpose]
  have h2 : (D⁻¹)ᵀ = (Dᵀ)⁻¹ := (Matrix.transpose_nonsing_inv D)
  have h3 : (Dᵀ)⁻¹ = (Dᵀ.det)⁻¹ • adjugate Dᵀ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have h4 : Matrix.mulVec (adjugate Dᵀ) w = cramer Dᵀ w := (cramer_eq_adjugate_mulVec Dᵀ w).symm
  rw [h1, h2, h3, Matrix.smul_mulVec, h4]
  simp only [Pi.smul_apply, smul_eq_mul, cramer_apply, Matrix.det_transpose]
  rw [← Matrix.det_transpose (Dᵀ.updateCol β w), Matrix.updateCol_transpose,
    Matrix.transpose_transpose, div_eq_inv_mul]

/-- **The order-zero left record at a native row as a determinant quotient.**  If the fixed block is
invertible, the constant coefficient of the left record at the row `β` is the determinant of
`JT` with the row value `B₀ β` replaced by the contact `s`, over the determinant of `JT`. -/
theorem coeff_zero_leftRecord_eq_det_div [Algebra ℚ K] (h : ℤ → K) (r : ℕ) (s : ℤ)
    (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (β : Fin k) :
    PowerSeries.constantCoeff (leftRecord h r s B₀ C₀ β) =
      (Matrix.of fun i j : Fin k => h (Function.update B₀ β s i - C₀ j)).det /
        (Matrix.of fun i j : Fin k => h (B₀ i - C₀ j)).det := by
  rw [coeff_zero_leftRecord h r s B₀ C₀ hD]
  change (Matrix.vecMul _ (Matrix.of fun i j : Fin k => h (B₀ i - C₀ j))⁻¹) β = _
  rw [vecMul_inv_apply_eq_det_div _]
  congr 2
  ext i j
  by_cases hi : i = β
  · subst hi; simp [Matrix.updateRow_apply]
  · simp [Matrix.updateRow_apply, hi]

/-- The fixed block is a unit when its constant matrix has nonzero determinant. -/
theorem isUnit_fixedBlock_det [Algebra ℚ K] (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hd : (Matrix.of fun i j : Fin k => h (B₀ i - C₀ j)).det ≠ 0) :
    IsUnit (fixedBlock h r B₀ C₀).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  rw [show PowerSeries.constantCoeff (fixedBlock h r B₀ C₀).det =
      ((fixedBlock h r B₀ C₀).map (PowerSeries.constantCoeff (R := K))).det from
      RingHom.map_det (PowerSeries.constantCoeff (R := K)) _, map_fixedBlock_constantCoeff]
  exact isUnit_iff_ne_zero.mpr hd

/-- **The order-zero left record is nonzero at a row** whose replaced Jacobi--Trudi determinant and
base determinant are both nonzero. -/
theorem coeff_zero_leftRecord_ne_zero [Algebra ℚ K] (h : ℤ → K) (r : ℕ) (s : ℤ)
    (B₀ C₀ : Fin k → ℤ) (β : Fin k)
    (hd : (Matrix.of fun i j : Fin k => h (B₀ i - C₀ j)).det ≠ 0)
    (hn : (Matrix.of fun i j : Fin k => h (Function.update B₀ β s i - C₀ j)).det ≠ 0) :
    PowerSeries.constantCoeff (leftRecord h r s B₀ C₀ β) ≠ 0 := by
  rw [coeff_zero_leftRecord_eq_det_div h r s B₀ C₀ (isUnit_fixedBlock_det h r B₀ C₀ hd) β]
  exact div_ne_zero hn hd

end SkewRibbonRecognition.Comparison
