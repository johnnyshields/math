/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/RatioStrips.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.Gridded
import SkewRestorationClock.Strip.Grid
import SkewRestorationClock.Operators.Diagram

/-!
# The ratio of two strip units is gridded

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»: "Set
`R_σ = U_{H^σ}/U_{T_K^σ}`.  Both ratios equal 1 below `p`."

If two series `U_H`, `U_T` of constant term `1` both agree below `N` with `γ · l(z^p)` for the same `γ`
(`lem:strip` for two outers over the same row strip) and series `l₁`, `l₂` of constant term `1`, then
`R = U_H / U_T`, `R⁻¹` are gridded below `N` and `R` agrees with `1` below `p`
(`ratio_gridded_of_strips`).  This replaces the calibration `lem_calibration_of_charts` for a pair of
composites over the same row strip.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewRestorationClock.Grid SkewRestorationClock.Strip SkewRestorationClock.Operators PowerSeries

theorem ratio_gridded_of_strips {p N : ℕ} (hp : 0 < p) (hpN : p ≤ N) {UH UT γ l₁ l₂ : LambdaField⟦X⟧}
    (hγ : constantCoeff γ ≠ 0) (hl1 : coeff 0 l₁ = 1) (hl2 : coeff 0 l₂ = 1)
    (hUH : constantCoeff UH = 1) (hUT : constantCoeff UT = 1)
    (hH : ∀ k, k < N → coeff k UH = coeff k (γ * gridExpand p l₁))
    (hT : ∀ k, k < N → coeff k UT = coeff k (γ * gridExpand p l₂)) :
    GriddedBelow p N (UH * UT⁻¹) ∧ GriddedBelow p N (UH * UT⁻¹)⁻¹ ∧
      constantCoeff (UH * UT⁻¹) = 1 ∧ AgreeBelow p (UH * UT⁻¹) 1 := by
  have hc1 : constantCoeff (gridExpand p l₁) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [gridExpand, hl1]
  have hc2 : constantCoeff (gridExpand p l₂) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; simp [gridExpand, hl2]
  have hUT0 : constantCoeff UT ≠ 0 := by rw [hUT]; exact one_ne_zero
  have hg2 : constantCoeff (γ * gridExpand p l₂) ≠ 0 := by
    rw [map_mul, hc2, mul_one]; exact hγ
  have aH : AgreeBelow N UH (γ * gridExpand p l₁) := hH
  have aT : AgreeBelow N UT (γ * gridExpand p l₂) := hT
  have aR : AgreeBelow N (UH * UT⁻¹) ((γ * gridExpand p l₁) * (γ * gridExpand p l₂)⁻¹) :=
    aH.mul (aT.inv hUT0 hg2)
  have e : (γ * gridExpand p l₁) * (γ * gridExpand p l₂)⁻¹ =
      gridExpand p l₁ * (gridExpand p l₂)⁻¹ := by
    rw [PowerSeries.mul_inv_rev]
    have : γ * γ⁻¹ = 1 := PowerSeries.mul_inv_cancel γ hγ
    calc γ * gridExpand p l₁ * ((gridExpand p l₂)⁻¹ * γ⁻¹)
        = (γ * γ⁻¹) * (gridExpand p l₁ * (gridExpand p l₂)⁻¹) := by ring
      _ = _ := by rw [this, one_mul]
  have hgr : GriddedBelow p N (gridExpand p l₁ * (gridExpand p l₂)⁻¹) := by
    rw [gridExpand_eq_expand hp.ne', gridExpand_eq_expand hp.ne']
    exact (griddedBelow_expand hp.ne' N l₁).div hp.ne' (griddedBelow_expand hp.ne' N l₂)
      (by rw [constantCoeff_expand, ← coeff_zero_eq_constantCoeff_apply, hl2]; exact one_ne_zero)
  have hG : GriddedBelow p N (UH * UT⁻¹) := hgr.of_agree (by rw [← e]; exact aR)
  have hc : constantCoeff (UH * UT⁻¹) = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_inv, hUH, hUT]; simp
  have hc' : constantCoeff (UH * UT⁻¹) ≠ 0 := by rw [hc]; exact one_ne_zero
  refine ⟨hG, hG.inv hp.ne' hc', hc, fun k hk => ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [coeff_zero_eq_constantCoeff_apply, hc, coeff_zero_eq_constantCoeff_apply, map_one]
  · rw [hG k (by omega) (fun h => by have := Nat.le_of_dvd hk0 h; omega), coeff_one,
      if_neg (by omega)]

end SkewRestorationClock.Probes
