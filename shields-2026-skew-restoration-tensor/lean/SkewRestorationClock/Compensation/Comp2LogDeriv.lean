/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2LogDeriv.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Grid.SmallSeries
import SkewRestorationClock.Operators.Variation
import SkewRestorationClock.Compensation.Comp2FSmall

/-!
# The logarithmic derivative of a congruence of unit series modulo a prime

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:free-action`): "Differentiate it logarithmically by `f°_{a,v}`", for the
congruence `eq:normal-border` of unit series.

For a local derivation `D` of `Frac Λ` (`LocDer`) with `D f = 0`, series `X`, `Y` with constant term `1` and regular
coefficients at `f` through degree `m`, and `X - Y` small at `f` through degree `m`, the logarithmic
derivatives `X⁻¹ ∂X` and `Y⁻¹ ∂Y` are congruent modulo `f` through degree `m`
(`logDeriv_congr`).  The logarithmic derivative of a product is the sum (`logDeriv_mul`), so the
congruence `U_H U_Y ≡ U_L U_R` gives `ℓ_H + ℓ_Y ≡ ℓ_L + ℓ_R` (`logDeriv_sum_congr`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid PowerSeries

variable {f : Lambda}

/-- The derivative of a regular element along a local derivation is regular. -/
theorem FLoc.deriv_reg (hf : Prime f) {D : DerOn LambdaField} (hloc : LocDer f D) {x : LambdaField}
    (hx : FLoc f x) : FLoc f (D x) := FLoc.deriv_of_loc hf hloc hx

theorem LocSeries.serD (hf : Prime f) {D : DerOn LambdaField} (hloc : LocDer f D) {m : ℕ}
    {X : LambdaField⟦X⟧} (hX : LocSeries f m X) : LocSeries f m (serD D X) :=
  fun d hd => by rw [coeff_serD]; exact FLoc.deriv_reg hf hloc (hX d hd)

theorem SmallSeries.serD (hf : Prime f) {D : DerOn LambdaField} (hloc : LocDer f D)
    (hD : D (algebraMap Lambda LambdaField f) = 0) {m : ℕ}
    {X : LambdaField⟦X⟧} (hX : SmallSeries f m X) : SmallSeries f m (serD D X) :=
  fun d hd => by
    rw [coeff_serD]
    exact FSmall.deriv_of_tangent hf hloc (by rw [hD]; exact FSmall.zero hf) (hX d hd)

theorem SmallSeries.zero (hf : Prime f) (m : ℕ) : SmallSeries f m (0 : LambdaField⟦X⟧) :=
  fun d _ => by rw [map_zero]; exact FSmall.zero hf

/-- **The logarithmic derivatives of congruent unit series are congruent.** -/
theorem logDeriv_congr (hf : Prime f) (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : D (algebraMap Lambda LambdaField f) = 0) {m : ℕ}
    {X Y : LambdaField⟦X⟧} (hX0 : constantCoeff X = 1) (hY0 : constantCoeff Y = 1)
    (hXl : LocSeries f m X) (hYl : LocSeries f m Y) (hs : SmallSeries f m (X - Y)) :
    SmallSeries f m (X⁻¹ * serD D X - Y⁻¹ * serD D Y) := by
  have hXi : LocSeries f m X⁻¹ := LocSeries.inv hf hXl hX0
  have hYi : LocSeries f m Y⁻¹ := LocSeries.inv hf hYl hY0
  have hXinv : X * X⁻¹ = 1 := PowerSeries.mul_inv_cancel X (by rw [hX0]; exact one_ne_zero)
  have hYinv : Y * Y⁻¹ = 1 := PowerSeries.mul_inv_cancel Y (by rw [hY0]; exact one_ne_zero)
  have hid : X⁻¹ * serD D X - Y⁻¹ * serD D Y =
      serD D (X - Y) * X⁻¹ + (Y - X) * (X⁻¹ * Y⁻¹ * serD D Y) := by
    rw [serD_sub]
    linear_combination (-(X⁻¹ * serD D Y)) * hYinv + (Y⁻¹ * serD D Y) * hXinv
  rw [hid]
  have h1 : SmallSeries f m (serD D (X - Y) * X⁻¹) :=
    SmallSeries.mul hf (SmallSeries.serD hf hloc hD hs) hXi
  have hneg : SmallSeries f m (Y - X) := by
    have := SmallSeries.sub hf (SmallSeries.zero hf m) hs
    simpa using this
  have h2 : SmallSeries f m ((Y - X) * (X⁻¹ * Y⁻¹ * serD D Y)) :=
    SmallSeries.mul hf hneg (LocSeries.mul hf (LocSeries.mul hf hXi hYi) (LocSeries.serD hf hloc hYl))
  intro d hd
  rw [map_add]
  exact FSmall.add' hf (h1 d hd) (h2 d hd)

/-- The logarithmic derivative of a product of unit series is the sum. -/
theorem logDeriv_mul {X Y : LambdaField⟦X⟧} (D : DerOn LambdaField) (hX0 : constantCoeff X = 1)
    (hY0 : constantCoeff Y = 1) :
    (X * Y)⁻¹ * serD D (X * Y) = X⁻¹ * serD D X + Y⁻¹ * serD D Y := by
  have hXinv : X * X⁻¹ = 1 := PowerSeries.mul_inv_cancel X (by rw [hX0]; exact one_ne_zero)
  have hYinv : Y * Y⁻¹ = 1 := PowerSeries.mul_inv_cancel Y (by rw [hY0]; exact one_ne_zero)
  have hXY : (X * Y)⁻¹ = X⁻¹ * Y⁻¹ := by
    rw [PowerSeries.mul_inv_rev, mul_comm]
  rw [hXY, serD_mul]
  linear_combination (X⁻¹ * serD D X) * hYinv + (Y⁻¹ * serD D Y) * hXinv

/-- **The congruence `U_H U_Y ≡ U_L U_R` gives `ℓ_H + ℓ_Y ≡ ℓ_L + ℓ_R`** for the logarithmic
derivatives `ℓ = U⁻¹ ∂U`, through degree `m`. -/
theorem logDeriv_sum_congr (hf : Prime f) (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : D (algebraMap Lambda LambdaField f) = 0) {m : ℕ}
    {UH UY UL UR : LambdaField⟦X⟧} (hH : constantCoeff UH = 1) (hY : constantCoeff UY = 1)
    (hL : constantCoeff UL = 1) (hR : constantCoeff UR = 1)
    (lH : LocSeries f m UH) (lY : LocSeries f m UY) (lL : LocSeries f m UL)
    (lR : LocSeries f m UR) (hs : SmallSeries f m (UH * UY - UL * UR)) :
    SmallSeries f m ((UH⁻¹ * serD D UH + UY⁻¹ * serD D UY) -
      (UL⁻¹ * serD D UL + UR⁻¹ * serD D UR)) := by
  have := logDeriv_congr hf D hloc hD (X := UH * UY) (Y := UL * UR)
    (by rw [map_mul, hH, hY, one_mul]) (by rw [map_mul, hL, hR, one_mul])
    (LocSeries.mul hf lH lY) (LocSeries.mul hf lL lR) hs
  rwa [logDeriv_mul _ hH hY, logDeriv_mul _ hL hR] at this

/-! ### Tangent directions

For `D f ≠ 0` the same statements hold when `D f` is small at `f` (the direction keeps the normal):
`D f = 0` is the special case. -/

theorem SmallSeries.serD_tan (hf : Prime f) (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : FSmall f (D (algebraMap Lambda LambdaField f))) {m : ℕ} {X : LambdaField⟦X⟧}
    (hX : SmallSeries f m X) : SmallSeries f m (Operators.serD D X) :=
  fun d hd => by rw [coeff_serD]; exact FSmall.deriv_of_tangent hf hloc hD (hX d hd)

/-- **`logDeriv_congr` along a tangent direction.** -/
theorem logDeriv_congr_tan (hf : Prime f) (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : FSmall f (D (algebraMap Lambda LambdaField f))) {m : ℕ}
    {X Y : LambdaField⟦X⟧} (hX0 : constantCoeff X = 1) (hY0 : constantCoeff Y = 1)
    (hXl : LocSeries f m X) (hYl : LocSeries f m Y) (hs : SmallSeries f m (X - Y)) :
    SmallSeries f m (X⁻¹ * serD D X - Y⁻¹ * serD D Y) := by
  have hXi : LocSeries f m X⁻¹ := LocSeries.inv hf hXl hX0
  have hYi : LocSeries f m Y⁻¹ := LocSeries.inv hf hYl hY0
  have hXinv : X * X⁻¹ = 1 := PowerSeries.mul_inv_cancel X (by rw [hX0]; exact one_ne_zero)
  have hYinv : Y * Y⁻¹ = 1 := PowerSeries.mul_inv_cancel Y (by rw [hY0]; exact one_ne_zero)
  have hid : X⁻¹ * serD D X - Y⁻¹ * serD D Y =
      serD D (X - Y) * X⁻¹ + (Y - X) * (X⁻¹ * Y⁻¹ * serD D Y) := by
    rw [serD_sub]
    linear_combination (-(X⁻¹ * serD D Y)) * hYinv + (Y⁻¹ * serD D Y) * hXinv
  rw [hid]
  have h1 : SmallSeries f m (serD D (X - Y) * X⁻¹) :=
    SmallSeries.mul hf (SmallSeries.serD_tan hf D hloc hD hs) hXi
  have hneg : SmallSeries f m (Y - X) := by
    have := SmallSeries.sub hf (SmallSeries.zero hf m) hs
    simpa using this
  have h2 : SmallSeries f m ((Y - X) * (X⁻¹ * Y⁻¹ * serD D Y)) :=
    SmallSeries.mul hf hneg (LocSeries.mul hf (LocSeries.mul hf hXi hYi) (LocSeries.serD hf hloc hYl))
  intro d hd
  rw [map_add]
  exact FSmall.add' hf (h1 d hd) (h2 d hd)

/-- **`logDeriv_sum_congr` along a tangent direction.** -/
theorem logDeriv_sum_congr_tan (hf : Prime f) (D : DerOn LambdaField) (hloc : LocDer f D)
    (hD : FSmall f (D (algebraMap Lambda LambdaField f))) {m : ℕ}
    {UH UY UL UR : LambdaField⟦X⟧} (hH : constantCoeff UH = 1) (hY : constantCoeff UY = 1)
    (hL : constantCoeff UL = 1) (hR : constantCoeff UR = 1)
    (lH : LocSeries f m UH) (lY : LocSeries f m UY) (lL : LocSeries f m UL)
    (lR : LocSeries f m UR) (hs : SmallSeries f m (UH * UY - UL * UR)) :
    SmallSeries f m ((UH⁻¹ * serD D UH + UY⁻¹ * serD D UY) -
      (UL⁻¹ * serD D UL + UR⁻¹ * serD D UR)) := by
  have := logDeriv_congr_tan hf D hloc hD (X := UH * UY) (Y := UL * UR)
    (by rw [map_mul, hH, hY, one_mul]) (by rw [map_mul, hL, hR, one_mul])
    (LocSeries.mul hf lH lY) (LocSeries.mul hf lL lR) hs
  rwa [logDeriv_mul _ hH hY, logDeriv_mul _ hL hR] at this

end SkewRestorationClock.Compensation
