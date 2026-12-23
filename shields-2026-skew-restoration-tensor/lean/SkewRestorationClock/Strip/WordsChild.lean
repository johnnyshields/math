/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsChild.lean (dependency closure of the cell admission)
import SkewRestorationClock.Strip.WordsDir
import SkewRestorationClock.Grid.StrictConcrete
import SkewRestorationClock.Grid.Gridded

/-!
# The direction along the strip of the opposite child

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`): "The two source ends give `Γ_E` times a grid unit, the trial and incident mate
child `Γ_K` times a grid unit, by `lem:strip`", and «Two lifts of the same local input»
(`eq:lifts`).

`endDir_child`: the direction `f° = z^{ap} b_x / (𝓗 Γ_E)` of the left source strip satisfies
`EndData.Dir` for the strip of a non-terminal child `E` when `Γ_K / Γ_E` is gridded below
`N_K p + w + 1`: `Γ_K (𝓗 f°) = (Γ_K / Γ_E) z^{ap} b_x ≡ z^{ap} b_x ρ(z^p)`.  `gammaPair_ratio_inv`
turns the statement of `Grid.gammaRatio_gridded` (the ratio `Γ_E / Γ_K`) into this form, and
`hY_inl` is the hypothesis `hY` of `free_action_final_strip_closed` for a non-terminal child.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Grid PowerSeries Matrix

variable {p : ℕ}

theorem inv_ratio {f g : LambdaField⟦X⟧} (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) :
    (f * g⁻¹)⁻¹ = g * f⁻¹ := by
  have hc : constantCoeff (f * g⁻¹) ≠ 0 := by
    rw [map_mul, PowerSeries.constantCoeff_inv]; exact mul_ne_zero hf (inv_ne_zero hg)
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc]
  calc g * f⁻¹ * (f * g⁻¹) = (g * g⁻¹) * (f * f⁻¹) := by ring
    _ = 1 := by rw [PowerSeries.mul_inv_cancel g hg, PowerSeries.mul_inv_cancel f hf, one_mul]

/-- `Γ_K / Γ_E` is gridded when `Γ_E / Γ_K` is. -/
theorem gammaPair_ratio_inv (hp : p ≠ 0) {n : ℕ} {BE BK : Diagram}
    (h : GriddedBelow p n (pairedG BE * (pairedG BK)⁻¹)) :
    GriddedBelow p n (gammaPair BK * (gammaPair BE)⁻¹) := by
  have hE : constantCoeff (gammaPair BE) ≠ 0 := by rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hK : constantCoeff (gammaPair BK) ≠ 0 := by rw [constantCoeff_gammaPair]; exact one_ne_zero
  have hc : constantCoeff (gammaPair BE * (gammaPair BK)⁻¹) ≠ 0 := by
    rw [map_mul, PowerSeries.constantCoeff_inv]; exact mul_ne_zero hE (inv_ne_zero hK)
  have := GriddedBelow.inv hp h hc
  rwa [show pairedG BE = gammaPair BE from rfl, show pairedG BK = gammaPair BK from rfl,
    inv_ratio hE hK] at this

/-- **The direction of the left source strip along the strip of a non-terminal child.** -/
theorem endDir_child {a : ℕ} (E EL : EndData p a) {W : LambdaField⟦X⟧}
    (x : Fin (EL.ω.width + 1) → LambdaField) (hx : rhoRow EL.ω.width W ⬝ᵥ x = 0)
    (hwK : E.ω.width = EL.ω.width)
    (hgrid : GriddedBelow p (E.N * p + E.ω.width + 1)
      (gammaPair (E.ω.compose E.R) * (gammaPair (EL.ω.compose EL.R))⁻¹))
    {D : DerOn LambdaField}
    (hvar : IsVariation D (Prof.span (cellProfile (E.ω.compose E.R)).2) jtSeries
      (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x)) :
    E.Dir D (fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) := by
  have hp0 : p ≠ 0 := by have := E.hf2; omega
  obtain ⟨ρ, hρ⟩ := (griddedBelow_iff hp0).1 hgrid
  have hE0 : constantCoeff (gammaPair (EL.ω.compose EL.R)) ≠ 0 := by
    rw [constantCoeff_gammaPair]; exact one_ne_zero
  refine ⟨bSeries W EL.ω.width x, ρ,
    fun n hn => coeff_bSeries_of_gt W _ x (by rw [← hwK] at *; omega),
    by rw [hwK]; exact coeff_bSeries_w_zero W _ x hx,
    fun n hn => coeff_fcirc_lt _ W _ a p x hn, hvar, ?_⟩
  intro n hn
  have hf : jtSeries * fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x =
      (X : LambdaField⟦X⟧) ^ (a * p) * bSeries W EL.ω.width x *
        (gammaPair (EL.ω.compose EL.R))⁻¹ := by
    have h1 := mul_fcirc (constantCoeff_HG (EL.ω.compose EL.R)) W EL.ω.width a p x
    have h2 := PowerSeries.mul_inv_cancel _ hE0
    calc jtSeries * fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x
        = (jtSeries * gammaPair (EL.ω.compose EL.R) *
            fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W EL.ω.width a p x) *
          (gammaPair (EL.ω.compose EL.R))⁻¹ := by
          linear_combination (-(jtSeries * fcirc (jtSeries * gammaPair (EL.ω.compose EL.R)) W
            EL.ω.width a p x)) * h2
      _ = _ := by rw [h1]
  rw [hf, gridExpand_eq_expand hp0]
  have key : AgreeBelow (E.N * p + E.ω.width + 1)
      (gammaPair (E.ω.compose E.R) * (gammaPair (EL.ω.compose EL.R))⁻¹ *
        ((X : LambdaField⟦X⟧) ^ (a * p) * bSeries W EL.ω.width x))
      (expand p hp0 ρ * ((X : LambdaField⟦X⟧) ^ (a * p) * bSeries W EL.ω.width x)) :=
    AgreeBelow.mul hρ (AgreeBelow.refl _ _)
  have e1 : gammaPair (E.ω.compose E.R) * ((X : LambdaField⟦X⟧) ^ (a * p) *
      bSeries W EL.ω.width x * (gammaPair (EL.ω.compose EL.R))⁻¹) =
      gammaPair (E.ω.compose E.R) * (gammaPair (EL.ω.compose EL.R))⁻¹ *
        ((X : LambdaField⟦X⟧) ^ (a * p) * bSeries W EL.ω.width x) := by ring
  rw [e1, key n (by omega)]
  ring_nf

end SkewRestorationClock.Strip
