/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoveredTurnedInd.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CoveredTurnedEndIH
import SkewRestorationClock.Compensation.Comp2PairInd
import SkewRestorationClock.Windows.BordersWinIH

/-!
# `CoveredTurnedDevInd` at the end head of a large component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(the clause "a free head opposite a covered one is native").

`CoveredTurnedDevIndEnd` is `Compensation.CoveredTurnedDevInd` with one extra hypothesis: a large
component `LargeComp PH p w a₀ l` whose end head is the mirror, `a₀ + l = M' + 1 - j`.
`coveredTurnedDevInd_end` proves it: the induction hypothesis of the first sentence of `lem:free-action`
for the source profile is `hIH_of_thmPitch` applied to `∀ m < n, ThmPitchAt m` (no `prop:admission`
needed); `chart_source_children` and `windowsAgree_component_of_childData` give the windows of the
component, and `coveredTurnedDevEnd` applies.  `CoveredTurnedDevIndRest` is the Ind statement for the
mirrors that are not the end head of a large component; `coveredTurnedDevInd_of_end_rest` splits
`CoveredTurnedDevInd` into the two.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

def CoveredTurnedDevIndEnd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ + l = M' + 1 - j) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

theorem coveredTurnedDevInd_end : CoveredTurnedDevIndEnd := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir hend
  subst hwid
  obtain ⟨a₀, l, hc1, hmj⟩ := hend
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hu
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := hχ.2
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hKspan : span χ.ω.E = p + χ.ω.width := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp] at hspE
    exact_mod_cast hspE
  have hwin' : WindowsAgree p χ.ω.E PH.cells := by
    have hne : H.Nonempty := hH.2.1
    have := windowsAgree_translate_right (Y := χ.ω.E) hne (-v) hwin
    rw [hHv, translate_translate_eq, neg_add_cancel, translate_zero] at this
    exact this
  have hcard : PF.cells.card = n := by rw [← hcardn, hu, card_translate]
  obtain ⟨v', hv'⟩ := hch
  have hIH' : ∀ (A B : ℕ) (h0 : IsPosComp (profRows PH, profCols PH) A B), p ≤ B - A →
      ∀ (S : Setting p χ.ω.width (B - A) (compProfile h0).schur PF PH) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + χ.ω.width < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = χ.ω.width ∧
        χ'.IsChartOf (S.cellOf k) :=
    fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS' hχ hv' rfl h0 hl (hcard ▸ ih) S k hk1 hk2 hsp
  have hch : χ.IsChartOf PF.cells := ⟨v', hv'⟩
  obtain ⟨-, hkids⟩ := chart_source_children hS' hχ.1 hch hχ.2 rfl hM' hIH' hω hωp hKspan hwin'
  obtain ⟨D, hD', hsD, hcd⟩ := hkids_of_charts (ω := χ.ω) (p := p) (w := χ.ω.width) hω hωp hkids
    a₀ l hc1
  have hwc := windowsAgree_component_of_childData PH hω hωp hD' hwin' hcd
  have hl1 : 1 ≤ l := by
    obtain ⟨A', B', hc', hl', hA', hB'⟩ := hc1
    by_contra hcon
    have : l = 0 := by omega
    subst this
    have hB'' : B' = a₀ * p + χ.ω.width := by rw [hB']; simp
    omega
  subst hsD
  exact coveredTurnedDevEnd F χ p hχ hF hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 hmir
    ⟨a₀, span D, hcd.2, hl1, hmj, hwc⟩


def CoveredTurnedDevIndRest : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      ¬ (∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ + l = M' + 1 - j) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

theorem coveredTurnedDevInd_of_end_rest (hR : CoveredTurnedDevIndRest) :
    Compensation.CoveredTurnedDevInd := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir
  by_cases hend : ∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ + l = M' + 1 - j
  · exact coveredTurnedDevInd_end n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM' j hj1
      hjM c1 c2 hmir hend
  · exact hR n ih F χ p hχ hF hcardn hD H hH hS hwin PH v hHv hwid hM' j hj1 hjM c1 c2 hmir hend

end SkewRestorationClock.Grid
