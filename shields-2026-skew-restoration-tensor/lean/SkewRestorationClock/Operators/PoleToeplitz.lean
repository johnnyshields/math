/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/PoleToeplitz.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.PoleSupport
import SkewRestorationClock.Operators.HeadAlgebra
import SkewRestorationClock.Operators.LowDerivative

/-!
# Values at the pole of the exterior multipliers

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "The initial input evaluated at this pole is therefore the actual
intrinsic input."

For a field map `ι` into Laurent series in the pole coordinate and a series `U` with regular
coefficients, `poleSeries ι U` is the series of the values at `T = 0` of the coefficients.  It is
multiplicative on regular series (`poleSeries_mul`), so the values at the pole of `U⁻¹` form the
inverse series (`poleSeries_inv`), and a vector whose image under the Toeplitz matrix of
`(poleSeries ι U)⁻¹` is `e` is the coefficient vector of `poleSeries ι U` (`pole_vector_eq`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix HahnSeries SkewRestorationClock.Ribbon

variable {K : Type*} [Field K]

/-- The series of the values at the pole of the coefficients of `U`. -/
noncomputable def poleSeries (ι : K →+* LaurentSeries KK) (U : PowerSeries K) : PowerSeries KK :=
  PowerSeries.mk fun s => (ι (coeff s U)).coeff 0

theorem coeff_poleSeries (ι : K →+* LaurentSeries KK) (U : PowerSeries K) (s : ℕ) :
    coeff s (poleSeries ι U) = (ι (coeff s U)).coeff 0 := coeff_mk _ _

theorem regular_coeff_zero_mul {f g : LaurentSeries KK} (hf : Regular f) (hg : Regular g) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  obtain ⟨φ, rfl⟩ := hf
  obtain ⟨ψ, rfl⟩ := hg
  have h : ∀ χ : PowerSeries KK, (HahnSeries.ofPowerSeries ℤ KK χ).coeff 0 = constantCoeff χ :=
    fun χ => by simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) χ 0
  rw [← map_mul, h, h, h, map_mul]

theorem poleSeries_mul (ι : K →+* LaurentSeries KK) (U V : PowerSeries K)
    (hU : ∀ n, Regular (ι (coeff n U))) (hV : ∀ n, Regular (ι (coeff n V))) :
    poleSeries ι (U * V) = poleSeries ι U * poleSeries ι V := by
  ext n
  rw [coeff_poleSeries, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, regular_coeff_zero_mul (hU _) (hV _), coeff_poleSeries, coeff_poleSeries]

theorem poleSeries_one (ι : K →+* LaurentSeries KK) :
    poleSeries ι (1 : PowerSeries K) = 1 := by
  ext n
  rw [coeff_poleSeries, PowerSeries.coeff_one, PowerSeries.coeff_one]
  split_ifs <;> simp

theorem poleSeries_inv (ι : K →+* LaurentSeries KK) (U : PowerSeries K)
    (h0 : constantCoeff U = 1) (hU : ∀ n, Regular (ι (coeff n U)))
    (hUi : ∀ n, Regular (ι (coeff n U⁻¹))) :
    poleSeries ι U⁻¹ = (poleSeries ι U)⁻¹ := by
  have hc : constantCoeff (poleSeries ι U) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_poleSeries, coeff_zero_eq_constantCoeff_apply,
      h0, map_one]
    simp
  rw [PowerSeries.eq_inv_iff_mul_eq_one (by rw [hc]; exact one_ne_zero), ← poleSeries_mul ι _ _ hUi hU,
    PowerSeries.inv_mul_cancel U (by rw [h0]; exact one_ne_zero), poleSeries_one]

/-- **The pole values of the border vector are the pole values of the gauge.** -/
theorem pole_vector_eq {w : ℕ} (Ubar : PowerSeries KK) (h0 : constantCoeff Ubar ≠ 0)
    (v : Fin (w + 1) → KK) (hv : mulMat w Ubar⁻¹ *ᵥ v = e0 w) : v = coeffVec w Ubar := by
  have h1 : mulMat w Ubar * mulMat w Ubar⁻¹ = 1 := by
    rw [← mulMat_mul, PowerSeries.mul_inv_cancel Ubar h0, mulMat_one]
  calc v = (mulMat w Ubar * mulMat w Ubar⁻¹) *ᵥ v := by rw [h1, Matrix.one_mulVec]
    _ = mulMat w Ubar *ᵥ (mulMat w Ubar⁻¹ *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    _ = coeffVec w Ubar := by rw [hv, mulMat_mulVec_e0]

theorem const_pole_matrix {w : ℕ} (ι : K →+* LaurentSeries KK) (U : PowerSeries K)
    (π : Fin (w + 1) → Fin (w + 1) → PowerSeries KK)
    (hP : ∀ i k, ι (mulMat w U⁻¹ i k) = HahnSeries.ofPowerSeries ℤ KK (π i k)) (i k : Fin (w + 1)) :
    constantCoeff (π i k) = mulMat w (poleSeries ι U⁻¹) i k := by
  have h : (ι (mulMat w U⁻¹ i k)).coeff 0 = (HahnSeries.ofPowerSeries ℤ KK (π i k)).coeff 0 := by
    rw [hP i k]
  have h2 : (HahnSeries.ofPowerSeries ℤ KK (π i k)).coeff 0 = constantCoeff (π i k) := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (π i k) 0
  rw [h2] at h
  rw [← h, mulMat_apply, mulMat_apply]
  split_ifs
  · rw [coeff_poleSeries]
  · simp

/-- **The values at the pole of the border vector equal those of the gauge `U`**, once the column
`P u` has pole value `e`. -/
theorem pole_border_eq {w : ℕ} (ι : K →+* LaurentSeries KK) (U : PowerSeries K)
    (h0 : constantCoeff U = 1) (hU : ∀ n, Regular (ι (coeff n U)))
    (hUi : ∀ n, Regular (ι (coeff n U⁻¹)))
    (π : Fin (w + 1) → Fin (w + 1) → PowerSeries KK) (υ : Fin (w + 1) → PowerSeries KK)
    (hP : ∀ i k, ι (mulMat w U⁻¹ i k) = HahnSeries.ofPowerSeries ℤ KK (π i k))
    (hcol : ∀ i, ∑ k, constantCoeff (π i k) * constantCoeff (υ k) = e0 w i) (s : Fin (w + 1)) :
    constantCoeff (υ s) = (ι (coeff (s : ℕ) U)).coeff 0 := by
  have hc : constantCoeff (poleSeries ι U) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_poleSeries, coeff_zero_eq_constantCoeff_apply,
      h0, map_one]
    simp
  have hv : mulMat w (poleSeries ι U)⁻¹ *ᵥ (fun k => constantCoeff (υ k)) = e0 w := by
    funext i
    rw [← poleSeries_inv ι U h0 hU hUi]
    simp only [Matrix.mulVec, dotProduct, ← const_pole_matrix ι U π hP]
    exact hcol i
  have := pole_vector_eq (poleSeries ι U) hc _ hv
  have h3 := congrFun this s
  simpa [coeffVec_apply, coeff_poleSeries] using h3

end SkewRestorationClock.Operators
