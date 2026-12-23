/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/PoleEv.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.PoleRegular

/-!
# The value at the pole of a regular Laurent series

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "All end matrices are regular at `χ = 0`.  Hence the paired residue
on
either board is the individual difference `B_1 - B_k` in that board's spanning read at the pole."

`ev0 f` is the coefficient of `T^0` of a Laurent series, the value at the pole of a regular one.  On
regular series it is multiplicative (`ev0_mul`).  `ev0_eq_zero_of_pole`: if `κ` has a pole (`ι κ` is
not
regular) and both `x` and `κ x` are regular, the value of `x` at the pole is zero.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Ribbon SkewGluing HahnSeries MvPolynomial Matrix

/-- The value at the pole: the coefficient of `T^0`. -/
def ev0 (f : LaurentSeries KK) : KK := f.coeff 0

theorem Regular.one : Regular (1 : LaurentSeries KK) := one_mem _

theorem Regular.zero : Regular (0 : LaurentSeries KK) := zero_mem _

theorem ev0_add (f g : LaurentSeries KK) : ev0 (f + g) = ev0 f + ev0 g := by
  simp [ev0]

theorem ev0_sub (f g : LaurentSeries KK) : ev0 (f - g) = ev0 f - ev0 g := by
  simp [ev0]

theorem ev0_neg (f : LaurentSeries KK) : ev0 (-f) = -ev0 f := by
  simp [ev0]

theorem ev0_zero : ev0 (0 : LaurentSeries KK) = 0 := by simp [ev0]

theorem ev0_one : ev0 (1 : LaurentSeries KK) = 1 := by
  simp [ev0, HahnSeries.coeff_one]

theorem ev0_ofPS (F : PowerSeries KK) :
    ev0 (HahnSeries.ofPowerSeries ℤ KK F) = PowerSeries.constantCoeff F := by
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (R := KK) F (0 : ℕ)
  simpa [ev0] using this

theorem ev0_mul {f g : LaurentSeries KK} (hf : Regular f) (hg : Regular g) :
    ev0 (f * g) = ev0 f * ev0 g := by
  obtain ⟨F, rfl⟩ := hf
  obtain ⟨G, rfl⟩ := hg
  rw [← map_mul, ev0_ofPS, ev0_ofPS, ev0_ofPS, map_mul]

/-- **A series with a pole times a regular series that is regular has value zero at the pole.** -/
theorem ev0_eq_zero_of_pole {κ x : LaurentSeries KK} (hκ : ¬ Regular κ) (hx : Regular x)
    (hp : Regular (κ * x)) : ev0 x = 0 := by
  by_contra h
  obtain ⟨F, rfl⟩ := hx
  obtain ⟨G, hG⟩ := hp
  have hF0 : PowerSeries.constantCoeff F ≠ 0 := by
    simpa [ev0_ofPS] using h
  apply hκ
  refine ⟨G * F⁻¹, ?_⟩
  symm
  have h1 : (HahnSeries.ofPowerSeries ℤ KK F) * (HahnSeries.ofPowerSeries ℤ KK F⁻¹) = 1 := by
    rw [← map_mul, PowerSeries.mul_inv_cancel F hF0, map_one]
  have hne : HahnSeries.ofPowerSeries ℤ KK F ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
  calc κ = (κ * HahnSeries.ofPowerSeries ℤ KK F) * HahnSeries.ofPowerSeries ℤ KK F⁻¹ := by
        rw [mul_assoc, h1, mul_one]
    _ = HahnSeries.ofPowerSeries ℤ KK (G * F⁻¹) := by rw [← hG, map_mul]

end SkewRestorationClock.Operators
