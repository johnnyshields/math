/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# Entries of the fixed-block inverse as cofactors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the entries of the left
record `leftRecord = ℋ_{s - C₀} D⁻¹` are cofactors of `D` over `det D`, the `k = 1` case of Jacobi's
complementary-minor identity.  Over a commutative ring with `IsUnit D.det`:

* `inv_apply_cofactor`: `(D⁻¹) i j * det D = det (D.updateRow j (Pi.single i 1))`.
* `leftRecord_mul_det`: `leftRecord h r s B₀ C₀ b * det D = ∑ c, ℋ_{s - C₀ c} * cofactor`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {k : ℕ}

theorem inv_apply_cofactor {R : Type*} [CommRing R] (D : Matrix (Fin k) (Fin k) R) (hD : IsUnit D.det) (i j : Fin k) :
    D⁻¹ i j * D.det = (D.updateRow j (Pi.single i 1)).det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply, smul_eq_mul, mul_assoc]
  obtain ⟨u, hu⟩ := hD
  rw [← hu, Ring.inverse_unit, mul_left_comm, Units.inv_mul, mul_one]

theorem leftRecord_mul_det {K : Type*} [CommRing K] (h : ℤ → K) (r : ℕ) (s : ℤ)
    (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (b : Fin k) :
    leftRecord h r s B₀ C₀ b * (fixedBlock h r B₀ C₀).det =
      ∑ c, respSeries h r (s - C₀ c) *
        ((fixedBlock h r B₀ C₀).updateRow b (Pi.single c 1)).det := by
  unfold leftRecord
  rw [Matrix.vecMul, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [mul_assoc, inv_apply_cofactor _ hD c b]

end SkewRibbonRecognition.Comparison
