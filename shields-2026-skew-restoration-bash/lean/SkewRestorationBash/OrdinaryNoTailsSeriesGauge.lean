/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# The actual lower cap as a unit series at a live pole

The constant lower-field solve is lifted to a polynomial coefficient series.
This is exactly the original full cap unit, including its inverse; its
specialization does not re-solve a separate local creation problem.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Constants

variable {L K : Type*} [Field L] [Field K]

/-- Form the unit series of an actual cap whose coefficients omit the selected raw. -/
noncomputable def noTailCapSeries (c : ℕ → L) (h₀ : c 0 = 1) : (PowerSeries L)ˣ :=
  normalizedSeriesUnit (PowerSeries.mk c) (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, h₀])

/-- Lift the fixed cap into polynomial coefficients without changing the gauge. -/
noncomputable def noTailCapSeriesLift (c : ℕ → L) (h₀ : c 0 = 1) : (PowerSeries L[X])ˣ :=
  Units.map (PowerSeries.map (Polynomial.C : L →+* L[X])).toMonoidHom (noTailCapSeries c h₀)

/-- Its original constant term is the genuine fixed unit. -/
theorem no_tail_cap_series_lift_constant (c : ℕ → L) (h₀ : c 0 = 1) :
    PowerSeries.constantCoeff (noTailCapSeriesLift c h₀ : PowerSeries L[X]) = 1 := by
  change PowerSeries.constantCoeff (PowerSeries.map (Polynomial.C : L →+* L[X])
    (PowerSeries.mk c)) = 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_mk, h₀, map_one]

/-- The lifted regular series gives exactly the original lower unit on the
inclusive window. This equality controls both moving factors. -/
theorem no_tail_live_gauge_of_constants (w : ℕ) (e : L[X] →+* K)
    (c : ℕ → L) (h₀ : c 0 = 1) :
    liveGauge w e (noTailCapSeriesLift c h₀) =
      Units.map (e.comp (Polynomial.C : L →+* L[X])).mapMatrix.toMonoidHom
        (toeplitzGaugeUnit (w + 1) h₀) := by
  apply Units.ext
  change (powerSeriesToeplitz w (PowerSeries.map (Polynomial.C : L →+* L[X])
    (PowerSeries.mk c))).map e = (Shields.toeplitzLower c (w + 1)).map (e.comp Polynomial.C)
  ext i j
  change e (Shields.toeplitzLower (fun k => PowerSeries.coeff k
      (PowerSeries.map (Polynomial.C : L →+* L[X]) (PowerSeries.mk c))) (w + 1) i j) =
    (e.comp Polynomial.C) (Shields.toeplitzLower c (w + 1) i j)
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h, ite_eq_left h, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  · rw [ite_eq_right h, ite_eq_right h, map_zero, map_zero]

/-- At every selected pole the evaluation of the lifted cap is its original
lower-field series. The equality is of units, not just their coefficients. -/
theorem no_tail_cap_series_lift_specialize (α : L) (c : ℕ → L) (h₀ : c 0 = 1) :
    Units.map (PowerSeries.map (evalRingHom α)).toMonoidHom (noTailCapSeriesLift c h₀) =
      noTailCapSeries c h₀ := by
  apply Units.ext
  change PowerSeries.map (evalRingHom α) (PowerSeries.map (Polynomial.C : L →+* L[X])
    (PowerSeries.mk c)) = PowerSeries.mk c
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_mk]
  change Polynomial.eval α (Polynomial.C (c k)) = c k
  rw [Polynomial.eval_C]

end Constants

/-- The actual original multiplier of a no-tail marked window is the
regular cap unit series required for live residue polarization. This bridge
uses only the actual inclusive cap cut and its genuine vacant last input. -/
theorem ordinary_no_tail_actual_regular_gauge {n w : ℕ} (D : NoTailRead n)
    (hw : w < n + 1) (hcut : HasPhysicalSquareCutBefore D.diagram (w + 1))
    (hv : NoTailVacant D.diagram w) (α : markedCapLowerField w) :
    ∃ g : (PowerSeries (Polynomial (markedCapLowerField w)))ˣ,
      PowerSeries.constantCoeff (g : PowerSeries (Polynomial (markedCapLowerField w))) = 1 ∧
      let P := (cellProfile D.diagram).2
      let x := wholeCreationCoefficients P D.top
      let hx : x 0 = 1 := embedded_creation_coefficient_zero (wholeProperRows P D.top)
        (wholeProperCols P D.top) (wholeProperInverse P) (whole_proper_cols_ne_zero P D.top)
      toeplitzGaugeUnit (w + 1) hx =
        liveGauge w (positiveRawEmbedding.comp (markedCapRawEval w)) g := by
  obtain ⟨h₀, hG⟩ := ordinary_no_tail_gauge_lower D hw hcut hv α
  let c := noTailLowerGauge D.diagram w α
  let e := positiveRawEmbedding.comp (markedCapRawEval w)
  refine ⟨noTailCapSeriesLift c h₀, no_tail_cap_series_lift_constant c h₀, ?_⟩
  have he : e.comp Polynomial.C = noTailLowerEmbedding w := by
    ext x
    change positiveRawEmbedding (markedCapRawEval w (Polynomial.C x)) =
      positiveRawEmbedding ((algebraMap (markedCapLowerField w) PhysicalCoframeField) x)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) x)
  have h := no_tail_live_gauge_of_constants w e c h₀
  rw [he] at h
  exact hG.trans h.symm

end SkewRestorationBash
