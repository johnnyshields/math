/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.FreeActionIndWin
import SkewRestorationClock.Grid.TurnedGreatestNative
import SkewRestorationClock.Grid.FreeHeadDevLarge
import SkewRestorationClock.Compensation.Comp2PairInd

/-!
# The free-head chain from a mark on the mate's own inner

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `lem:native-pair`) and «Private return» (`lem:windows`: `K` is the mate's own inner).

`MateMarkChoiceInd` says the windows of a mate are those of the mark `χ.ω` of the source or of its half-turn.
It is false when the source is not minimal (two Schur-equal inners `E1`, `E2` with different windows).
`MateMarkExistsInd` replaces it: a mate `H` has a legal mark `ωK` of pitch `p` and the width of `χ.ω` whose
inner has the windows of `H` (`lem:windows`, `prop:admission`), and `ωK ∘ χ.D` has the Schur function of the
source.  Then `⟨χ.D, ωK⟩` is a proper legal chart of `ωK ∘ χ.D` of the same area, a source of which `H` is
a mate with the windows of its mark, so the chain stated with the windows of the mark of the chart applies to it
(`markChart_facts`).  The conclusions (`headDev` of the mate) do not mention the source.

* `freeHeadDevFreeLarge_of_exists`, `freeHeadDevFree_of_exists`: `FreeHeadDevFree(Large)` from
  `MateMarkExistsInd` and the zero-corner statement (and `CoveredTurnedDevInd` for the heads that are not
  large spans);
* `turnedGreatestNativeAny_of_win`, `coveredTurnedDevInd_of_exists`: `CoveredTurnedDevInd` from
  `MateMarkExistsInd` and `FreeZeroCornerDevIndLarge`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes PowerSeries Matrix

set_option maxHeartbeats 3200000

/-- **A legal mark on the mate's own inner.**  `ωK` has pitch `p`, the width of the mark of the chart, the
windows of the mate, and `ωK ∘ χ.D` has the Schur function of the source. -/
def MateMarkExistsInd : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
      ∃ ωK : MarkedInner, ωK.IsLegal ∧ ωK.period = p ∧ ωK.width = χ.ω.width ∧
        WindowsAgree p ωK.E H ∧ cellSchur (ωK.compose χ.D) = cellSchur F

/-- The chart `⟨χ.D, ωK⟩` is a proper legal chart of `ωK ∘ χ.D`, which has the area of the source. -/
theorem markChart_facts {F : Diagram} {χ : Chart} {p : ℕ} {ωK : MarkedInner}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hωK : ωK.IsLegal) (hperK : ωK.period = p)
    (hwK : ωK.width = χ.ω.width) (hcomp : cellSchur (ωK.compose χ.D) = cellSchur F) :
    IsProperLegalOfPitch (⟨χ.D, ωK⟩ : Chart) p ∧
      (⟨χ.D, ωK⟩ : Chart).IsChartOf (ωK.compose χ.D) ∧ (ωK.compose χ.D).card = F.card := by
  obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hEK : 2 ≤ ωK.E.card := by
    have h1 := SkewRestorationClock.Windows.span_le_card' ωK.E
    have h2 : (span ωK.E : ℤ) = ωK.period + ωK.width := hωK.1.span_eq
    rw [hperK] at h2
    omega
  have hDc : IsConnectedSkew χ.D := hχ.1.1
  have hB : IsConnectedSkew (ωK.compose χ.D) := hωK.isConnectedSkew_compose hDc
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]
    exact isConnectedSkew_translate t (hχ.1.2.2.2.isConnectedSkew_compose hDc)
  refine ⟨⟨⟨hDc, hχ.1.2.1, hEK, hωK⟩, hperK⟩, ⟨0, ?_⟩, ?_⟩
  · unfold Chart.parent
    exact SkewGluing.translate_zero.symm
  · exact SkewAreaInduction.card_eq_of_cellSchur_eq hB hFc hcomp

theorem nativePairResidueIndLarge_fst_of_exists (hME : MateMarkExistsInd) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p χ.ω.width a₁ j) →
      (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1))) →
      (Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∨
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS r PH v hHv M' hM' j hj1 hjM hL hcuts hcor
  obtain ⟨ωK, hωK, hperK, hwK, hwin, hcomp⟩ := hME n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨hχ', hF', hcard'⟩ := markChart_facts hχ hF hωK hperK hwK hcomp
  have hS' : cellSchur H = cellSchur (ωK.compose χ.D) := hS.trans hcomp.symm
  obtain ⟨c1, c2, t1, t2⟩ := hcuts
  have hsp : Prof.span PH = (M' + 1) * p + ωK.width := by
    rw [span_mate_of_chart hχ' hF' hD hS' PH v hHv]
    exact congrArg (fun x => x * p + ωK.width) hM'
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ' hF'
  rw [← hwK] at hcor c2 t2 hL ⊢
  have hLc := corner_of_npr_hyp PH hsp hjM hwp c1 c2 t1 t2 hcor
  exact nativePairPlainIndLarge n ih (ωK.compose χ.D) ⟨χ.D, ωK⟩ p hχ' hF' (hcard'.trans hn) hD H hH hS' hwin PH v hHv
    rfl hM' j hj1 hjM hL c1 c2 hLc

theorem nativePairResidueInd_fst_of_exists (hME : MateMarkExistsInd)
    (hT : CoveredTurnedDevInd) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 →
      (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1))) →
      (Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∨
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS r PH v hHv M' hM' j hj1 hjM hcuts hcor
  obtain ⟨ωK, hωK, hperK, hwK, hwin, hcomp⟩ := hME n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨hχ', hF', hcard'⟩ := markChart_facts hχ hF hωK hperK hwK hcomp
  have hS' : cellSchur H = cellSchur (ωK.compose χ.D) := hS.trans hcomp.symm
  obtain ⟨c1, c2, t1, t2⟩ := hcuts
  have hsp : Prof.span PH = (M' + 1) * p + ωK.width := by
    rw [span_mate_of_chart hχ' hF' hD hS' PH v hHv]
    exact congrArg (fun x => x * p + ωK.width) hM'
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ' hF'
  rw [← hwK] at hcor c2 t2 ⊢
  have hLc := corner_of_npr_hyp PH hsp hjM hwp c1 c2 t1 t2 hcor
  exact nativePairPlainInd_of_inputs twoSpanningProd (coveredOppositeDevInd_of_all (coveredOppositeDevAllInd_of_turned hT)) n ih (ωK.compose χ.D) ⟨χ.D, ωK⟩ p hχ' hF' (hcard'.trans hn) hD H hH hS' hwin PH v hHv
    rfl hM' j hj1 hjM c1 c2 hLc

theorem turnedGreatestNativeAny_of_win (hDevL : FreeHeadDevFreeLarge) :
    TurnedGreatestNativeAny := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS hwin r PH v hHv w hwid M' hM' t ⟨a₁, hL1⟩ hall hnot
  subst hwid
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨v', hHv'⟩ := rotate_mate_cells PH hHv
  obtain ⟨-, hR1⟩ := largeComp_rotate' hsp hL1
  have hfree : ∀ a₀ l, LargeMateComp (SkewGluing.rotate H) p χ.ω.width a₀ l →
      ¬ (a₀ ≤ t ∧ t ≤ a₀ + l) := by
    intro a₀ l hM ⟨h1, h2⟩
    have hc := (largeMateComp_iff PH.rotate hHv' p χ.ω.width a₀ l).1 hM
    exact hnot ⟨a₀, l, hc, hc.pos, h1, h2⟩
  have hwR : WindowsAgree p χ.ω.E (SkewGluing.rotate H) ∨
      WindowsAgree p χ.ω.rotate.E (SkewGluing.rotate H) := by
    refine Or.inr ?_
    have hEc : IsConnectedSkew χ.ω.E := (hχ.1.2.2.2).1.1
    exact windowsAgree_rotate (Y := χ.ω.E) hEc hH hwin
  have key := lem_free_action_ind_turned_win hDevL n ih F χ p hχ hF hcardn hD H hH hS hwR
    PH.rotate v' hHv' ⟨_, t, hR1⟩ t (Or.inr ⟨_, hR1⟩) hfree
  rw [hM'] at key
  exact key.2


theorem freeHeadDevFreeLarge_of_exists (hME : MateMarkExistsInd) (hZ : FreeZeroCornerDevIndLarge) :
    FreeHeadDevFreeLarge := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree r PH v hHv hL hspP cs s t R C hb hI hT c1 c2
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  by_cases hc : Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
    Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
  · exact hZ n ih F χ p hχ hF hn hD H hH hS PH v hHv hM' j hj1 (by omega) hL hfree c1 c2 hc.1 hc.2
  · have hsp' : Prof.span PH = (M' + 1) * p + χ.ω.width := by rw [hspP, hM']
    obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp' (by omega) c1 c2
    refine nativePairResidueIndLarge_fst_of_exists hME n ih F χ p hχ hF hn hD H hH hS PH v hHv hM' j
      hj1 (by omega) hL ⟨c1, c2, t1, t2⟩ ?_
    by_contra hcon
    exact hc (by simpa only [not_or, not_not] using hcon)

theorem freeHeadDevFree_of_exists (hME : MateMarkExistsInd) (hT : CoveredTurnedDevInd)
    (hZ : FreeZeroCornerDevInd) : FreeHeadDevFree := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree r PH v hHv hspP cs s t R C hb hI hT' c1 c2
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  by_cases hc : Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
    Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
  · exact hZ n ih F χ p hχ hF hn hD H hH hS PH v hHv hM' j hj1 (by omega) hfree c1 c2 hc.1 hc.2
  · have hsp' : Prof.span PH = (M' + 1) * p + χ.ω.width := by rw [hspP, hM']
    obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp' (by omega) c1 c2
    refine nativePairResidueInd_fst_of_exists hME hT n ih F χ p hχ hF hn hD H hH hS PH v hHv hM' j hj1
      (by omega) ⟨c1, c2, t1, t2⟩ ?_
    by_contra hcon
    exact hc (by simpa only [not_or, not_not] using hcon)

theorem coveredTurnedDevInd_of_exists (hME : MateMarkExistsInd) (hZ : FreeZeroCornerDevIndLarge) :
    CoveredTurnedDevInd :=
  coveredTurnedDevInd_of_start (coveredTurnedDevIndStart_of_tgnAny
    (turnedGreatestNativeAny_of_win (freeHeadDevFreeLarge_of_exists hME hZ)))

/-- **`FreeHeadDevFree` from `MateMarkExistsInd` and `FreeZeroCornerDevInd` alone.** -/
theorem freeHeadDevFree_of_exists_zeroCorner (hME : MateMarkExistsInd) (hZ : FreeZeroCornerDevInd) :
    FreeHeadDevFree :=
  freeHeadDevFree_of_exists hME
    (coveredTurnedDevInd_of_exists hME (freeZeroCornerDevIndLarge_of_all hZ)) hZ

/-- **`lem:free-action` for a free head `a ∈ {1, t}`, with the mark of the mate.**  `ωK` has the windows of the
mate and `ωK ∘ χ.D` the Schur function of the source (`MateMarkExistsInd`); the conclusion is the first
sentence and `FreeNative` for the mark `ωK` or its half-turn. -/
theorem lem_free_action_ind_K (hDevL : FreeHeadDevFreeLarge) :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
        WindowsAgree p ωK.E H → cellSchur (ωK.compose χ.D) = cellSchur F →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      (∃ a₀ l, LargeComp PH p ωK.width a₀ l) →
      ∀ a : ℕ, (a = 1 ∨ ∃ a₀, LargeComp PH p ωK.width a₀ a) →
        (∀ a₀ l, LargeMateComp H p ωK.width a₀ l → ¬ (a₀ ≤ a ∧ a ≤ a₀ + l)) →
        FreeHeadAction PH p (span χ.D) a ωK.width ∧
        ((WindowsAgree p ωK.E PH.cells ∧ FreeNative PH ωK p (span χ.D) a) ∨
          (WindowsAgree p ωK.rotate.E PH.cells ∧ FreeNative PH ωK.rotate p (span χ.D) a)) := by
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwin hcomp r PH v hHv hlarge a ha hfree
  obtain ⟨hχ', hF', hcard'⟩ := markChart_facts hχ hF hωK hperK hwK hcomp
  have hS' : cellSchur H = cellSchur (ωK.compose χ.D) := hS.trans hcomp.symm
  exact lem_free_action_ind_win hDevL n ih (ωK.compose χ.D) ⟨χ.D, ωK⟩ p hχ' hF' (hcard'.trans hn) hD H hH
    hS' (Or.inl hwin) PH v hHv hlarge a ha hfree

end SkewRestorationClock.Grid
