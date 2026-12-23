-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/RowRecordOrder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/RowRecordOrder.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/RowRecordOrder.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LeftRecordUnique

/-!
# The first two orders of the left record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:finite-block`, `ph:first-response`): the left record
`L = ℋ_{s - C₀} D(u)⁻¹` of the fixed block `D(u) = (ℋ_{b - c}(u))`, `ℋ_d(u) = ∑ h_{nr + d} u^n`, is
read at orders zero and one from the constant block `D₀ = (h_{b - c})` and the linear block
`D₁ = (h_{r + b - c})`.

* `fixedBlock_det_isUnit`: `D(u)` is invertible over the power series when `D₀` is invertible.
* `leftRecord_order_zero`, `leftRecord_order_one`: the equations `L₀ D₀ = ℋ_{s - C₀}(0)` and
  `L₁ D₀ + L₀ D₁ = [u¹] ℋ_{s - C₀}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

variable {K : Type*} [Field K] {k : ℕ}

/-- The constant block `D₀ = (h_{b - c})`. -/
def blockZero (h : ℤ → K) (B₀ C₀ : Fin k → ℤ) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun b c => h (B₀ b - C₀ c)

/-- The linear block `D₁ = (h_{r + b - c})`. -/
def blockOne (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun b c => h ((r : ℤ) + B₀ b - C₀ c)

theorem fixedBlock_map_constantCoeff (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ) :
    (fixedBlock h r B₀ C₀).map (PowerSeries.constantCoeff) = blockZero h B₀ C₀ := by
  ext b c
  simp [fixedBlock, blockZero, respSeries]

theorem fixedBlock_det_isUnit (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (h0 : IsUnit (blockZero h B₀ C₀).det) : IsUnit (fixedBlock h r B₀ C₀).det := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have : PowerSeries.constantCoeff (fixedBlock h r B₀ C₀).det = (blockZero h B₀ C₀).det := by
    rw [RingHom.map_det]
    exact congrArg Matrix.det (fixedBlock_map_constantCoeff h r B₀ C₀)
  rw [this]
  exact h0

/-- The column equations of the left record, coefficientwise. -/
theorem leftRecord_column_eq (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (h0 : IsUnit (blockZero h B₀ C₀).det) (c : Fin k) :
    ∑ b, leftRecord h r s B₀ C₀ b * respSeries h r (B₀ b - C₀ c) = respSeries h r (s - C₀ c) := by
  have hD := fixedBlock_det_isUnit h r B₀ C₀ h0
  have e : Matrix.vecMul (leftRecord h r s B₀ C₀) (fixedBlock h r B₀ C₀) =
      fun c => respSeries h r (s - C₀ c) := by
    unfold leftRecord
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hD, Matrix.vecMul_one]
  have := congrFun e c
  simpa [Matrix.vecMul, dotProduct, fixedBlock] using this

/-- **Order zero**: `L₀ D₀ = ℋ_{s - C₀}(0)`. -/
theorem leftRecord_order_zero (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (h0 : IsUnit (blockZero h B₀ C₀).det) (c : Fin k) :
    ∑ b, PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b) * h (B₀ b - C₀ c) = h (s - C₀ c) := by
  have := congrArg (PowerSeries.coeff 0) (leftRecord_column_eq h r s B₀ C₀ h0 c)
  simpa [map_sum, PowerSeries.coeff_mul, respSeries] using this

/-- **Order one**: `L₁ D₀ + L₀ D₁ = [u¹] ℋ_{s - C₀}`. -/
theorem leftRecord_order_one (h : ℤ → K) (r : ℕ) (s : ℤ) (B₀ C₀ : Fin k → ℤ)
    (h0 : IsUnit (blockZero h B₀ C₀).det) (c : Fin k) :
    ∑ b, (PowerSeries.coeff 1 (leftRecord h r s B₀ C₀ b) * h (B₀ b - C₀ c) +
        PowerSeries.coeff 0 (leftRecord h r s B₀ C₀ b) * h ((r : ℤ) + B₀ b - C₀ c)) =
      h ((r : ℤ) + s - C₀ c) := by
  have := congrArg (PowerSeries.coeff 1) (leftRecord_column_eq h r s B₀ C₀ h0 c)
  simp only [map_sum, PowerSeries.coeff_mul, respSeries, PowerSeries.coeff_mk,
    Finset.Nat.antidiagonal_succ, Finset.Nat.antidiagonal_zero] at this
  simp only [mul_comm, Nat.cast_one, mul_one] at this
  rw [show (r : ℤ) + s - C₀ c = r + (s - C₀ c) by ring, ← this]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [show (r : ℤ) + B₀ b - C₀ c = r + (B₀ b - C₀ c) by ring]
  simp [mul_comm, add_comm]

end SkewRibbonRecognition.Comparison
