/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/TwoSlotFiber.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.FiberFinal
import SkewRestorationClock.Statements.Reductions
import SkewRestorationClock.Operators.ChartVaries

/-!
# `cor:two-slot-criterion` from `thm:fiber`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The prescribed marked fiber»
(`sec:fiber`, `cor:two-slot-criterion`): "Assume the word condition.  For connected `F, H` with
`s_F = s_H`, induct on `|F|`.  If `H = F` or `F*`, take the one-factor presentations.  Otherwise
`prop:two-slots` gives a proper legal chart on `F`.  Choose a source minimum `F = D ∘_ω E`, not
necessarily at the pitch supplied by the word condition.  By `thm:fiber`, `H = B ∘_ω E` or
`B ∘_{ω*} E*`, with `B` connected and `s_B = s_D`.  Since `|B| = |D| < |F|`, apply the induction
hypothesis to `D, B` and append the indicated marked factors."

The statement `CorTwoSlotCriterion` (`Statements.Headline`) is the paper's: the classification
holds iff every connected `F` with a connected Schur mate other than `F`, `F*` has a pitch
`2 ≤ p ≤ ⌊N_F / 2⌋` with at most two labeled residues varying.

* `commonPresentations_of_fiber`: the word condition and `ThmFiberNew` give `CommonPresentations`,
  by the induction on `|F|` above.
* `classification_to_twoSlotCondition_of_chart`: the converse implication, without `ThmPitch`.
* `corTwoSlotCriterion_of_fiber`: `CorTwoSlotCriterion` from `ThmFiberNew`.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing

/-- Composing with a translated outer: the composite is a translate of the composite with the
untranslated one. -/
theorem exists_translate_compose (ω : MarkedInner) {D X F : Diagram} (hX : X.Nonempty)
    {a s : ℤ × ℤ} (hD : D = translate a X) (hF : F = translate s (ω.compose D)) :
    ∃ u : ℤ × ℤ, F = translate u (ω.compose X) :=
  ⟨s + ω.outerShift a, by
    rw [hF, hD, MarkedInner.compose_translate_outer a hX ω, translate_translate]⟩

/-- **The word condition and `thm:fiber` give common presentations.** -/
theorem commonPresentations_of_fiber (hFib : ThmFiberNew) (hT : TwoSlotCondition) :
    CommonPresentations := by
  suffices H : ∀ n : ℕ, ∀ F G : Diagram, F.card = n → IsConnectedSkew F → IsConnectedSkew G →
      cellSchur F = cellSchur G →
      ∃ π π' : Presentation, π.IsLegal ∧ π'.IsLegal ∧ π.Corresponds π' ∧
        (∃ t : ℤ × ℤ, F = translate t π.value) ∧ ∃ t : ℤ × ℤ, G = translate t π'.value from
    fun F G hF hG hs => H _ F G rfl hF hG hs
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F G hn hF hG hs
    by_cases hrot : RotationMates F G
    · exact ⟨.first F, .first G, hF, hG, hrot, ⟨0, (translate_zero).symm⟩,
        ⟨0, (translate_zero).symm⟩⟩
    have hroot : HasProperChart F := by
      obtain ⟨p, hp2, hpN, hcard⟩ := hT F hF ⟨G, hG, hs.symm, hrot⟩
      have hM : 2 ≤ span F / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hspan : span F = span F / p * p + span F % p := by
        rw [Nat.mul_comm (span F / p) p]; exact (Nat.div_add_mod (span F) p).symm
      obtain ⟨χ, hχ, hc⟩ := twoSlotsChartExists F hF p (span F / p) (span F % p) hp2 hM
        (Nat.mod_lt _ (by omega)) hspan hcard
      exact ⟨χ, hχ.1, hc⟩
    obtain ⟨χ, hχ⟩ := Chart.exists_isSourceMinimal hroot
    have hfib := (hFib F χ χ.period.toNat (isProperLegalOfPitch_toNat hχ.1) hχ).1
    have hGmem : G ∈ markedFiber χ.ω (cellSchur χ.D) := by
      rw [← hfib]; exact ⟨hG, hs.symm⟩
    obtain ⟨B, hB, -, hBs, hGB⟩ := hGmem
    have hDc : IsConnectedSkew χ.D := hχ.1.1
    have hlt : χ.D.card < n := by
      rw [← hn]; exact hχ.1.outer_card_lt_of_chartOf hχ.2.1
    obtain ⟨π₀, π₀', hl, hl', hc, ⟨a, ha⟩, ⟨b, hb⟩⟩ :=
      ih χ.D.card hlt χ.D B rfl hDc hB hBs.symm
    have hP₀ : π₀.value.Nonempty := (Presentation.isConnectedSkew_value hl).2.1
    have hP₀' : π₀'.value.Nonempty := (Presentation.isConnectedSkew_value hl').2.1
    have hω : χ.ω.IsLegal := hχ.1.2.2.2
    obtain ⟨s, hs'⟩ := hχ.2.1
    have hF' : F = translate s (χ.ω.compose χ.D) := hs'
    obtain ⟨u, hu⟩ := exists_translate_compose χ.ω hP₀ ha hF'
    rcases hGB with ⟨t, ht⟩ | ⟨t, ht⟩
    · obtain ⟨u', hu'⟩ := exists_translate_compose χ.ω hP₀' hb ht
      exact ⟨.step π₀ χ.ω, .step π₀' χ.ω, ⟨hl, hω⟩, ⟨hl', hω⟩,
        ⟨hc, Or.inl (MarkedInner.EquivTranslate.refl _)⟩, ⟨u, hu⟩, ⟨u', hu'⟩⟩
    · obtain ⟨u', hu'⟩ := exists_translate_compose χ.ω.rotate hP₀' hb ht
      exact ⟨.step π₀ χ.ω, .step π₀' χ.ω.rotate, ⟨hl, hω⟩,
        ⟨hl', MarkedInner.isLegal_rotate hω⟩,
        ⟨hc, Or.inr (MarkedInner.EquivTranslate.refl _)⟩, ⟨u, hu⟩, ⟨u', hu'⟩⟩

/-- **`cor:two-slot-criterion`, the word condition gives the classification**, from `thm:fiber`. -/
theorem twoSlotCondition_to_classification_of_fiber (hFib : ThmFiberNew) :
    TwoSlotCondition → ConnectedClassification :=
  fun hT => connectedClassification_iff.mpr (commonPresentations_of_fiber hFib hT)

/-- **`cor:two-slot-criterion`, the classification gives the word condition.**  A pair
`F`, `H` outside one rotation orbit has a proper chart on `F` (terminal rigidity); its pitch lies in
the range by the span law, and the closed words of the parent of a chart have at most two varying
labeled residues (`eq:ports`, `varies_le_two_of_chartOf`), without `thm:pitch`. -/
theorem classification_to_twoSlotCondition_of_chart :
    ConnectedClassification → TwoSlotCondition := by
  intro hC F hF hmate
  obtain ⟨H, hH, hs, hnr⟩ := hmate
  have hTR := commonPresentations_to_terminalRigidity olsonHarrisComposition gluing component_key
    (connectedClassification_iff.mp hC) (cellSchur F)
  have hroot : HasProperChart F := by
    by_contra hno
    exact hnr (hTR.1 F H ⟨hF, rfl⟩ ⟨hH, hs⟩ hno)
  obtain ⟨χ, h1, h2⟩ := hroot
  have hpp := isProperLegalOfPitch_toNat h1
  obtain ⟨hN, -, hM, hp2, -⟩ := hpp.span_data h2
  refine ⟨χ.period.toNat, hp2, ?_, ?_⟩
  · have : 2 * χ.period.toNat ≤ span F := by
      rw [hN]
      calc 2 * χ.period.toNat ≤ span χ.D * χ.period.toNat := Nat.mul_le_mul_right _ hM
        _ ≤ _ := Nat.le_add_right _ _
    omega
  · exact Operators.varies_le_two_of_chartOf hpp h2 hF (v := 0) (translate_zero).symm

/-- **`cor:two-slot-criterion`** from `thm:fiber`. -/
theorem corTwoSlotCriterion_of_fiber (hFib : ThmFiberNew) : CorTwoSlotCriterion :=
  ⟨classification_to_twoSlotCondition_of_chart, twoSlotCondition_to_classification_of_fiber hFib⟩

/-- **`cor:two-slot-criterion`** from `thm:pitch` and the named inputs of the appendices:
`LemRedSupply`, `LemJointTransfer`, `LemPrivatePeriod`. -/
theorem corTwoSlotCriterion_of_period_inputs (hThm : ThmPitch) (hRS : Domino.LemRedSupply)
    (hJT : Domino.LemJointTransfer) (hPP : Domino.LemPrivatePeriod) : CorTwoSlotCriterion :=
  corTwoSlotCriterion_of_fiber (thmFiberNew_of_period_inputs hThm hRS hJT hPP)

end SkewRestorationClock
