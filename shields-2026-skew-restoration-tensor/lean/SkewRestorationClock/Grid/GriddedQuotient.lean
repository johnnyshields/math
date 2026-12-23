/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/GriddedQuotient.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Strip.WordsStripBelow
import SkewRestorationClock.Grid.ChildProjTurn
import SkewRestorationClock.Grid.CalibrationComposites
import SkewRestorationClock.Strip.RowOuter

/-!
# The quotient of the component's unit by the board's unit is gridded

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`) and `lem:strip`: "both triangular multipliers for `P` use the same already extended
ratio".

`gridded_quotient_of_strip`: let `Y` be the profile of a child `ω ∘ D` (`cellProfile (ω ∘ D) = ⟨_, Y⟩`),
`T` a trial outer and `U'` a series whose quotient by the turned unit of `ω ∘ T` is gridded below
`n₀ ≤ t p + 1`.  If `n₀ ≤ (span D) p`, `n₀ ≤ (span T) p` then `U_Y^- / U'` is gridded below `n₀`, with
`U_Y^-` the turned unit of the board of `Y`.  The two ratios of composite units over one row outer are
gridded by `lem:strip` (the turned clause), their quotient is the quotient of two `gridExpand` series.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Domino PowerSeries Matrix

theorem constantCoeff_turnedUnit {m : ℕ} (Q : Profile m) :
    constantCoeff (unitU (Prof.span Q) (antiT (Prof.properPaddedInverse Q)) jtSeries) = 1 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse Q
  have hL' := isPaddedInverse_antiT (H := jtSeries) hL
  refine constantCoeff_unitU _ _ (hL'.row_eq_zero 0 ?_)
  intro h
  obtain ⟨z, hz, hz0⟩ := Finset.mem_map.mp h
  have : z = Fin.last _ := by
    have := congrArg Fin.rev hz0
    simpa using this
  exact Prof.properPadded_last_notMem Q (this ▸ hz)

theorem gridded_quotient_of_strip {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal) (hper : ω.period = p)
    (hf : 2 ≤ p) {D T R : Diagram} {l M N : ℕ} (hD : IsConnectedSkew D) (hT : IsConnectedSkew T)
    (hR : IsConnectedSkew R) (hspD : span D = l) (hspT : span T = M) (hspR : span R = N)
    (hlN : l < N) (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    {ny : ℕ} (Y : Profile ny) (e : cellProfile (ω.compose D) = ⟨ny, Y⟩)
    {U' : LambdaField⟦X⟧} (hU' : constantCoeff U' ≠ 0) {n₀ : ℕ} (hn₁ : n₀ ≤ l * p) (hn₂ : n₀ ≤ M * p)
    (hratio : GriddedBelow p n₀ (U' *
      (unitU (Prof.span (cellProfile (ω.compose T)).2) (antiT (bdL (ω.compose T))) jtSeries)⁻¹)) :
    GriddedBelow p n₀
      (unitU (Prof.span Y) (antiT (Prof.properPaddedInverse Y)) jtSeries * U'⁻¹) := by
  have hp0 : 0 < p := by omega
  have hp' : p ≠ 0 := hp0.ne'
  obtain ⟨lD, lD', cD, hD0, hD0', hDP, hDT, -⟩ := lem_strip hω hper hf hD hR hspD hspR hlN hRrow
  obtain ⟨lT, lT', cT, hT0, hT0', hTP, hTT, -⟩ := lem_strip hω hper hf hT hR hspT hspR hMN hRrow
  set a := unitU (Prof.span (cellProfile (ω.compose D)).2) (antiT (bdL (ω.compose D))) jtSeries
    with ha
  set b := unitU (Prof.span (cellProfile (ω.compose T)).2) (antiT (bdL (ω.compose T))) jtSeries
    with hb
  set u := unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R))) jtSeries
    with hu
  have hYa : unitU (Prof.span Y) (antiT (Prof.properPaddedInverse Y)) jtSeries = a := by
    rw [ha]; unfold bdL
    generalize cellProfile (ω.compose D) = Q at e ⊢
    subst e; rfl
  rw [hYa]
  have ca : constantCoeff a ≠ 0 := by
    rw [ha]; unfold bdL
    generalize cellProfile (ω.compose D) = Q
    obtain ⟨n', Q'⟩ := Q
    rw [constantCoeff_turnedUnit Q']; exact one_ne_zero
  have cb : constantCoeff b ≠ 0 := by
    rw [hb]; unfold bdL
    generalize cellProfile (ω.compose T) = Q
    obtain ⟨n', Q'⟩ := Q
    rw [constantCoeff_turnedUnit Q']; exact one_ne_zero
  have cu : constantCoeff u ≠ 0 := by
    rw [hu]; unfold bdL
    generalize cellProfile (ω.compose R) = Q
    obtain ⟨n', Q'⟩ := Q
    rw [constantCoeff_turnedUnit Q']; exact one_ne_zero
  have cGD : constantCoeff (gridExpand p lD') = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [gridExpand, coeff_mk] using hD0'
  have cGT : constantCoeff (gridExpand p lT') = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simpa [gridExpand, coeff_mk] using hT0'
  have hGD : GriddedBelow p n₀ (gridExpand p lD') := fun k _ hk => coeff_gridExpand_of_not_dvd _ hk
  have hGT : GriddedBelow p n₀ (gridExpand p lT') := fun k _ hk => coeff_gridExpand_of_not_dvd _ hk
  have h1 : AgreeBelow n₀ a (u * gridExpand p lD') := fun k hk => hDT k (by omega)
  have h2 : AgreeBelow n₀ b (u * gridExpand p lT') := fun k hk => hTT k (by omega)
  have cuT : constantCoeff (u * gridExpand p lT') ≠ 0 := by
    rw [map_mul, cGT]; simpa using cu
  have h3 : AgreeBelow n₀ (a * b⁻¹) (u * gridExpand p lD' * (u * gridExpand p lT')⁻¹) :=
    h1.mul (h2.inv cb cuT)
  have e3 : u * gridExpand p lD' * (u * gridExpand p lT')⁻¹ =
      gridExpand p lD' * (gridExpand p lT')⁻¹ := by
    rw [PowerSeries.mul_inv_rev]
    have : u * gridExpand p lD' * ((gridExpand p lT')⁻¹ * u⁻¹) =
        (u * u⁻¹) * (gridExpand p lD' * (gridExpand p lT')⁻¹) := by ring
    rw [this, PowerSeries.mul_inv_cancel u cu, one_mul]
  have hq1 : GriddedBelow p n₀ (a * b⁻¹) := by
    refine GriddedBelow.of_agree ?_ h3
    rw [e3]
    exact hGD.div hp' hGT (by rw [cGT]; exact one_ne_zero)
  have cr : constantCoeff (U' * b⁻¹) ≠ 0 := by
    rw [map_mul, PowerSeries.constantCoeff_inv]; exact mul_ne_zero hU' (inv_ne_zero cb)
  have hq2 : GriddedBelow p n₀ (U' * b⁻¹)⁻¹ := hratio.inv hp' cr
  have e4 : (U' * b⁻¹)⁻¹ = b * U'⁻¹ := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one cr] 
    have : b * U'⁻¹ * (U' * b⁻¹) = (b * b⁻¹) * (U' * U'⁻¹) := by ring
    rw [this, PowerSeries.mul_inv_cancel b cb, PowerSeries.mul_inv_cancel U' hU', one_mul]
  rw [e4] at hq2
  have e5 : a * U'⁻¹ = (a * b⁻¹) * (b * U'⁻¹) := by
    have : (a * b⁻¹) * (b * U'⁻¹) = a * (b⁻¹ * b) * U'⁻¹ := by ring
    rw [this, PowerSeries.inv_mul_cancel b cb, mul_one]
  rw [e5]
  exact hq1.mul hp' hq2

end SkewRestorationClock.Grid
