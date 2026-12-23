/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/HeadlineProofs.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.TwoMarkNativeFinal
import SkewRestorationClock.Grid.RouteFinalInputs
import SkewRestorationClock.Compensation.Comp2JointFinal
import SkewRestorationClock.Domino.CanonicalColors
import SkewRestorationClock.Probes.Assembly
import SkewRestorationClock.Domino.PitchOnly
import SkewRestorationClock.Domino.LiftHorizonS4
import SkewRestorationClock.Domino.LeadBridge8

/-!
# Reconstruction, the marked fiber, and the domino comparisons

Formalizes the main results of `shields-2026-skew-restoration-clock.tex` (`thm:pitch`,
`thm:fiber`, `thm:prime`, `cor:two-slot-criterion`, and `prop:domino-minimum`) and discharges the
pitch input of the appendix results.
-/

namespace SkewRestorationClock

/-- Reconstruction at a given pitch (`thm:pitch`). -/
theorem thm_pitch : ThmPitch :=
  Ribbon.thmPitch_of_two_inputs Cell.propAdmission_unconditional Grid.freeHeadIsNative_twoMark

/-- The prescribed marked fiber (`thm:fiber`). -/
theorem thm_fiber : ThmFiberNew := thmFiberNew_of_pitch thm_pitch

open SkewGluing in
/-- Both factors of any prescribed presentation satisfy the area bounds in `thm:fiber`. -/
theorem fiber_factor_areas {F B : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hm : χ.IsSourceMinimal F)
    (hB : IsConnectedSkew B) (hSB : cellSchur B = cellSchur χ.D) :
    (2 ≤ B.card ∧ B.card < F.card) ∧
    (2 ≤ χ.ω.E.card ∧ χ.ω.E.card < F.card) ∧
    (2 ≤ (rotate χ.ω.E).card ∧ (rotate χ.ω.E).card < F.card) := by
  have ha := (thm_fiber F χ p hχ hm).2.2
  have hb := card_eq_of_cellSchur_eq hχ.1.1 hB.1 hSB
  rw [hb, Chart.card_rotate]
  exact ⟨⟨ha.1, ha.2.1⟩, ha.2.2, ha.2.2⟩

/-- Source minimality gives the prescribed-fiber inclusion at every pitch. -/
theorem fiber_of_source_minimal : QUnrestricted := by
  intro F χ hm H hH
  have hf := (thm_fiber F χ χ.period.toNat (isProperLegalOfPitch_toNat hm.1) hm).1
  exact hf ▸ hH

/-- At prime pitch the prescribed fiber is the connected class (`thm:prime`). -/
theorem thm_prime : ThmPrime := thmPrime_of_thmPitch thm_pitch

/-- The connected classification is equivalent to the two-slot condition. -/
theorem cor_two_slot_criterion : CorTwoSlotCriterion := corTwoSlotCriterion_of_fiber thm_fiber

/-- The source-minimal domino comparison has an empty color (`prop:domino-minimum`). -/
theorem prop_domino_minimum : Domino.DominoMinimumOnCharts :=
  Domino.dominoMinimumOnCharts_of_multirow
    (Domino.propDominoMinimum_iff.mp (propDominoMinimum_of_pitch thm_pitch))

namespace Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators

/-- The order-two exclusion (`lem:order-two`). -/
theorem lem_order_two : LemOrderTwo := lemOrderTwo_pitch_only thm_pitch

/-- The strip products and triple identity at the lift horizon (`lem:lift-horizon`). -/
theorem lem_lift_horizon : LiftHorizonS := liftHorizonS_of_pitch thm_pitch

/-- The signed level relations (`lem:signed`). -/
theorem lem_signed : SignedRegular := signedRegular_of_pitch thm_pitch

/-- The generating-shift case of the smaller-pitch construction. -/
theorem lem_smaller : LemSmaller :=
  lemSmaller_of_chain thm_pitch blueReachBound (orderedStep_of_pitch'' thm_pitch)
    (ceiling_of_pitch_only thm_pitch) (smallerFromRegular_of (regularVaries_of thm_pitch))

/-- Copying the contrast from an individual entry of greatest reach (`eq:copy`). -/
theorem lem_component_copy {p r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    (hhU : (h : ℤ) < indU S₁ S₂ S₃ S₄) (hbU : (b : ℤ) < indU S₁ S₂ S₃ S₄)
    {S : AnyStrip LambdaField p jtSeries} (hSm : S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄)
    {a c : Fin p} (hac : (a : ℕ) + indU S₁ S₂ S₃ S₄ = c) (hne : constM S.L a c ≠ 0)
    {n : ℕ} (hn0 : 0 < n) (hnU : n + h < indU S₁ S₂ S₃ S₄) :
    sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + a + n) =
      sLevel (redMat S₁ S₂ S₃) (-(h : ℤ)) (h + n) :=
  component_copy thm_pitch ctx hhU hbU hSm hac hne hn0 hnU

/-- The reach bound of a simultaneous copied entry (`lem:component-copy`). -/
theorem lem_component_copy_bound {p r w q h b x : ℕ} {PF PH : Profile (r + 1)}
    {χ χ' : Chart} {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (ctx : LiftContext p r w q h b x PF PH χ χ' S₁ S₂ S₃ S₄)
    (hℓ : ((h + x : ℕ) : ℤ) < indU S₁ S₂ S₃ S₄)
    {S : AnyStrip LambdaField p jtSeries} (hSm : S = S₁ ∨ S = S₂ ∨ S = S₃ ∨ S = S₄)
    {a c : Fin p} (hac : (a : ℕ) + indU S₁ S₂ S₃ S₄ = c) (hne : constM S.L a c ≠ 0)
    (hwa : w < (a : ℕ)) (hsim1 : (c : ℤ) ≡ w [ZMOD q])
    (hsim2 : (c : ℤ) ≡ (indU S₁ S₂ S₃ S₄ : ℤ) [ZMOD q]) :
    indU S₁ S₂ S₃ S₄ + 2 * x ≤ p + w :=
  component_copy_bound thm_pitch ctx hℓ hSm hac hne hwa hsim1 hsim2

/-- Regularity descends one reach at a time (`lem:ordered-step`). -/
theorem lem_ordered_step : OrderedStep := orderedStep_of_pitch'' thm_pitch

/-- The greatest simultaneous reach bound (`lem:ceiling`). -/
theorem lem_ceiling : Ceiling := ceiling_of_pitch_only thm_pitch

/-- The red supply and blue period (`lem:red-supply`). -/
theorem lem_red_supply : LemRedSupply := Proper.lemRedSupply_of_pitch thm_pitch

/-- Transfer to the periods of the individual lists (`lem:joint-transfer`). -/
theorem lem_joint_transfer : LemJointTransfer := Joint.lemJointTransfer_of_pitch thm_pitch

/-- The fixed-cost bound (`lem:fixed-cost`). -/
theorem lem_fixed_cost : LemFixedCost := lemFixedCost_of_thmPitch thm_pitch

end Domino
end SkewRestorationClock
