/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPaired
import SkewRestorationBash.Exit.RibbonOrdinaryAsymZeroRegularAll
import SkewRestorationBash.Exit.RibbonOrdinaryAsymGauge

/-!
# The tensor row as the image of a polynomial row

The product of two affine cap gauges is the image of a series over the polynomial ring in the pole
variable, so its reversed coefficient row is the image of a polynomial row, with value `1` at the
pole.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewAreaInduction (PhysicalCoframeField)
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w

/-- An affine series over the lower field lifts to a series over the polynomial ring, with the
constant coefficient evaluating at the pole to the center's constant. -/
theorem affine_series_lift (α : Low) (c s : PowerSeries Low) :
    ∃ ĝ : PowerSeries Low[X], PowerSeries.map (markedCapRawEval w) ĝ =
        c.map (algebraMap Low PhysicalCoframeField) +
          PowerSeries.C (markedCapRawEval w (X - C α)) *
            s.map (algebraMap Low PhysicalCoframeField) ∧
      (PowerSeries.constantCoeff ĝ).eval α = PowerSeries.constantCoeff c := by
  let φ : Low →+* PhysicalCoframeField := algebraMap Low PhysicalCoframeField
  have hφ : ∀ l, markedCapRawEval w (C l) = φ l := fun l => by simp [markedCapRawEval, φ]
  refine ⟨c.map (C : Low →+* Low[X]) + PowerSeries.C (X - C α) * s.map (C : Low →+* Low[X]),
    ?_, ?_⟩
  · have hm : ∀ t : PowerSeries Low,
        PowerSeries.map (markedCapRawEval w) (PowerSeries.map (C : Low →+* Low[X]) t) =
          PowerSeries.map φ t := by
      intro t
      ext n
      simp only [PowerSeries.coeff_map, hφ]
    simp only [map_add, map_mul, PowerSeries.map_C, hm]
    rfl
  · simp only [map_add, map_mul, PowerSeries.constantCoeff_C, constantCoeff_map',
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
      Polynomial.eval_X, sub_self, zero_mul, add_zero]

/-- The tensor row of two readings with actual-cap centers and slopes is the image of a polynomial
row with value `1` at the pole. -/
theorem tensor_row_exists {HA HB : Diagram} (α : Low)
    (Ra Rb : OrdinaryBalancedReading (rawBeforePole w : Matrix (Fin (w + 1)) (Fin (w + 1))
      PhysicalCoframeField) (ordinaryBalancedRaw w α))
    (hcA : Ra.center = ordinaryMappedCapCenter HA w α) (hsA : Ra.slope = ordinaryMappedCapSlope HA w)
    (hcB : Rb.center = ordinaryMappedCapCenter HB w α) (hsB : Rb.slope = ordinaryMappedCapSlope HB w) :
    ∃ r : Fin (w + 1) → Low[X],
      (∀ i, markedCapRawEval w (r i) =
        coframeRow w ((Ra.gauge : PowerSeries PhysicalCoframeField) *
          (Rb.gauge : PowerSeries PhysicalCoframeField)) i) ∧
      (r (Fin.last w)).eval α = 1 := by
  have hχ : ordinaryBalancedRaw w α = markedCapRawEval w (X - C α) := by
    simp [markedCapRawEval, ordinaryBalancedRaw]
  have hlift : ∀ (R : OrdinaryBalancedReading (rawBeforePole w : Matrix (Fin (w + 1))
      (Fin (w + 1)) PhysicalCoframeField) (ordinaryBalancedRaw w α)) (D : Diagram),
      R.center = ordinaryMappedCapCenter D w α → R.slope = ordinaryMappedCapSlope D w →
      ∃ ĝ : PowerSeries Low[X], PowerSeries.map (markedCapRawEval w) ĝ =
          (R.gauge : PowerSeries PhysicalCoframeField) ∧ (PowerSeries.constantCoeff ĝ).eval α = 1 := by
    intro R D hc hs
    obtain ⟨ĝ, h1, h2⟩ := affine_series_lift α
      ((directedMarkedCapCenter D w α : Polynomial Low) : PowerSeries Low)
      ((directedMarkedCapSlope D w : Polynomial Low) : PowerSeries Low)
    refine ⟨ĝ, ?_, ?_⟩
    · rw [h1, ← hχ, ← ordinaryMappedCapCenter_eq, ← ordinaryMappedCapSlope_eq, ← hc, ← hs]
      exact R.affine.symm
    · rw [h2]
      have hu := R.unit_center
      rw [hc, ordinaryMappedCapCenter_eq, constantCoeff_map'] at hu
      exact (RingHom.injective (algebraMap Low PhysicalCoframeField)) (by rw [hu, map_one])
  obtain ⟨ĝA, hA1, hA2⟩ := hlift Ra HA hcA hsA
  obtain ⟨ĝB, hB1, hB2⟩ := hlift Rb HB hcB hsB
  refine ⟨fun i => PowerSeries.coeff (Fin.rev i).val (ĝA * ĝB), ?_, ?_⟩
  · intro i
    change markedCapRawEval w (PowerSeries.coeff (Fin.rev i).val (ĝA * ĝB)) =
      PowerSeries.coeff (Fin.rev i).val ((Ra.gauge : PowerSeries PhysicalCoframeField) *
        (Rb.gauge : PowerSeries PhysicalCoframeField))
    rw [← hA1, ← hB1, ← PowerSeries.coeff_map, map_mul]
  · change (PowerSeries.coeff (Fin.rev (Fin.last w)).val (ĝA * ĝB)).eval α = 1
    rw [Fin.rev_last, Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      Polynomial.eval_mul, hA2, hB2, one_mul]

end SkewRestorationBash
