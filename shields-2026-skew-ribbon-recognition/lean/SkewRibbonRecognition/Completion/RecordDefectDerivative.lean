/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.SeriesDerivation
import SkewRibbonRecognition.Completion.OutsideConstants
import SkewRibbonRecognition.Cofaces.RowRecordOrder

/-!
# The variation of the order-one record correction

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:gradient`.  The
order-one record of `J` with a returned shift is
`R_b = -cf_b / cf' + (1/cf') · D · (D₀⁻¹)_{c₀ b}` (`cf' = cf_{r+s}`, `D` the column-`0` sum of `cf`,
`c₀` the index of the native column `0`; `leftRecord_order_one_of_flags_defect`).  Its variation
in a derivation `d` is the product rule: `d(D₀⁻¹) = -D₀⁻¹ (d D₀) D₀⁻¹` (`derivation_inv`),
`d(1/cf') = -d cf' / cf'²`, and `d D = ∑_x (d cf_x · h_x + cf_x · d h_x)`.

* `record_defect_derivative`: the explicit expression of `d R_b`.

Checked numerically by `scripts/check_left_record_defect_der.py`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [Field K] [Algebra ℚ K] {m : Type*} [Fintype m] [DecidableEq m]

theorem record_defect_derivative (d : Derivation ℚ K K) (cfb cfp Dc : K) (hcfp : cfp ≠ 0)
    (D0 : Matrix m m K) (hD0 : IsUnit D0.det) (c0 b : m) :
    d (-cfb / cfp + (1 / cfp) * Dc * D0⁻¹ c0 b) =
      -(d cfb * cfp - cfb * d cfp) / cfp ^ 2 +
        ((-(d cfp) / cfp ^ 2) * Dc * D0⁻¹ c0 b + (1 / cfp) * d Dc * D0⁻¹ c0 b -
          (1 / cfp) * Dc * (D0⁻¹ * derMatrix d D0 * D0⁻¹) c0 b) := by
  have hinv : d (D0⁻¹ c0 b) = -((D0⁻¹ * derMatrix d D0 * D0⁻¹) c0 b) := by
    have := congrFun (congrFun (derivation_inv d D0 hD0) c0) b
    simpa [derMatrix, Matrix.map_apply] using this
  have h1 : d (cfp⁻¹) = -(d cfp) / cfp ^ 2 := by
    rw [Derivation.leibniz_inv]; simp only [smul_eq_mul]; field_simp
  have e1 : -cfb / cfp = -cfb * cfp⁻¹ := by rw [div_eq_mul_inv]
  have e2 : (1 / cfp) = cfp⁻¹ := one_div cfp
  rw [e1, e2]
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_neg, hinv, h1]
  field_simp
  ring


/-- **The J-side entry correction.**  For the column-`0` sum `Dc = ∑_{x∈X} cf_x h_x` and the constant
block `D₀ = (h_{B_i - C_j})`, the variation of the record correction in a derivation `d` is the
expression of `record_defect_derivative` with `d Dc = ∑_x (d cf_x · h_x + cf_x · d h_x)` and
`(d D₀)_{ij} = d h_{B_i - C_j}` written out. -/
theorem entry_correction_J (d : Derivation ℚ K K) (h cf : ℤ → K) (X : Finset ℤ)
    {k : ℕ} (B C : Fin k → ℤ) (cfb cfp : K) (hcfp : cfp ≠ 0) (hD0 : IsUnit (blockZero h B C).det) (c0 b : Fin k) :
    d (-cfb / cfp + (1 / cfp) * (∑ x ∈ X, cf x * h x) * (blockZero h B C)⁻¹ c0 b) =
      -(d cfb * cfp - cfb * d cfp) / cfp ^ 2 +
        ((-(d cfp) / cfp ^ 2) * (∑ x ∈ X, cf x * h x) * (blockZero h B C)⁻¹ c0 b +
          (1 / cfp) * (∑ x ∈ X, (d (cf x) * h x + cf x * d (h x))) *
            (blockZero h B C)⁻¹ c0 b -
          (1 / cfp) * (∑ x ∈ X, cf x * h x) *
            ((blockZero h B C)⁻¹ * Matrix.of (fun i j => d (h (B i - C j))) *
              (blockZero h B C)⁻¹) c0 b) := by
  have hDc : d (∑ x ∈ X, cf x * h x) = ∑ x ∈ X, (d (cf x) * h x + cf x * d (h x)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
  have hder : derMatrix d (blockZero h B C) = Matrix.of (fun i j => d (h (B i - C j))) := rfl
  rw [record_defect_derivative d cfb cfp _ hcfp (blockZero h B C) hD0 c0 b, hDc, hder]

end SkewRibbonRecognition.Comparison
