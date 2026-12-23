/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailAsymmetricExit
import SkewRestorationBash.Exit.TwoTailSpanningSectorExit
import SkewRestorationBash.Exit.TwoTailSpBalancedUnconditional
import SkewRestorationBash.Exit.TwoTailAllEastPrivateUnconditional
import SkewRestorationBash.Exit.TwoTailLiveSiteUnconditional
import SkewRestorationBash.Exit.TopologyExitReduced

/-!
# The balanced two-tail exit, from the split-zero sector

A chart with both tails and every reflected pair of coarse source steps balanced has the native
zero board of the mark spanning or not in its HH frame.

* **Spanning zero board.**  `tts_spanning_sector_chart_unconditional`: with a live pin
  `tts_balanced_chart_unconditional`, with every pin zero in both readings
  `tts_allEast_chart_unconditional`.
* **Nonspanning zero board with a live site.**  `tt_chart_of_balanced_live_site_unconditional`.
* **Nonspanning zero board, no live site.**  The split-zero sector, taken here as the hypothesis
  `tts_RibbonOrdinarySplitZeroLowerHHExit`.

Attachment case (b) passes through antitransposition exactly as in the asymmetric exit.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- **The two-tail exit with a spanning zero board, with no private-stationarity premise.** -/
theorem tts_spanning_sector_chart_unconditional {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ) := by
  refine tts_spanning_sector_chart hχ hW hHH hI hH hs hph hTT hNF hNH (fun hAsym => ?_)
  have hna : ∀ j : ℕ, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j := by
    intro j hj hjM
    by_contra h
    exact hAsym ⟨j, hj, hjM, h⟩
  by_cases hlive : ∃ j : ℕ, 0 < j ∧ j < span χ.D ∧ ordinarySourceLiveBit χ.D j = true
  · obtain ⟨j₀, hj₀, hj₀M, hlf⟩ := hlive
    exact tts_balanced_private_unconditional hχ hW hHH hI hH hs hph hTT hNF hNH hna hj₀ hj₀M hlf
  · have hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false := by
      intro j hj hjM
      cases h : ordinarySourceLiveBit χ.D j
      · rfl
      · exact absurd ⟨j, hj, hjM, h⟩ hlive
    have hz1 : ∀ j : ℕ, 0 < j → j < span χ.D →
        ordinarySourceLiveBit (rotate χ.D) j = false := fun j hj hjM =>
      (hna j hj hjM).symm.trans (hz0 j hj hjM)
    exact tts_allEast_private_unconditional hχ hW hHH hI hH hs hph hTT hNF hNH hz0 hz1

/-- The split-zero sector in the HH frame: both tails, a nonspanning native zero board, balanced
source and no live site. -/
def tts_RibbonOrdinarySplitZeroLowerHHExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart) (s t : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.case = .a → χ.ω.IsPhases s t → TwoTailSector χ.ω s t → ¬ OneTailAsymmetric χ →
    ¬ OneTailLiveSite χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty

/-- **The balanced two-tail exit in the HH frame, from the split-zero sector.** -/
theorem tt_balanced_lowerHH_of_splitZero (hsz : tts_RibbonOrdinarySplitZeroLowerHHExit) :
    ∀ (F H : Diagram) (χ : Chart) (s t : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
      χ.ω.case = .a → χ.ω.IsPhases s t → (s < χ.ω.widthZ ∧ 0 < t) → ¬ OneTailAsymmetric χ →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty := by
  intro F H χ s t hχ hH hEq hI hW hHH hph ⟨hsw, ht⟩ hna
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨v, hv⟩ := hχ.2.1
  have htr : F = translate v (χ.ω.compose χ.D) := hv
  have hc : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    (Chart.isSourceMinimal_translate_iff χ (χ.ω.compose χ.D) v).mp (by rwa [← htr])
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rwa [htr, cellSchur_translate] at hEq
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := hω.1.isConnectedSkew_compose hχ.1.1
  have hNH : span H = (span H - 1) + 1 := by have := span_pos hH; omega
  have hNF₀ : span (χ.ω.compose χ.D) = (span H - 1) + 1 := by
    rw [span_eq_of_cellSchur_eq hF₀ hH hEq₀]; exact hNH
  have hna' : ∀ j : ℕ, 0 < j → j < span χ.D →
      ordinarySourceLiveBit χ.D j = ordinarySourceLiveBit (rotate χ.D) j := by
    intro j hj hjM
    by_contra h
    exact hna ⟨j, hj, hjM, h⟩
  by_cases hsp : OrdinaryZeroSpans χ.ω.W s t
  · obtain ⟨ψ, h1, h2, h3, -⟩ := tts_spanning_sector_chart_unconditional hc hW hHH hI hH hEq₀ hph
      ⟨hsw, ht, hsp⟩ hNF₀ hNH
    exact ⟨ψ, h1, h2, h3⟩
  · by_cases hlive : OneTailLiveSite χ
    · obtain ⟨j₀, hj₀, hj₀M, hlf⟩ := hlive
      exact tt_chart_of_balanced_live_site_unconditional hc hW hHH hI hH hEq₀ hph
        ⟨hsw, ht, hsp⟩ hNF₀ hNH hj₀ hj₀M hlf hna'
    · exact hsz F H χ s t hχ hH hEq hI hW hHH hph ⟨hsw, ht, hsp⟩ hna hlive

/-- **The balanced two-tail exit, from the split-zero sector.** -/
theorem ribbonOrdinaryTwoTailBalancedExit_of_splitZero
    (hsz : tts_RibbonOrdinarySplitZeroLowerHHExit) : RibbonOrdinaryTwoTailBalancedExit := by
  intro F H χ hχ hH hs hI hW hord hl hu hBal
  have hlow := tt_balanced_lowerHH_of_splitZero hsz
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  have hsw : s < χ.ω.widthZ := (MarkedInner.hasLowerTail_iff hph).mp hl
  have ht : 0 < t := (MarkedInner.hasUpperTail_iff hph).mp hu
  have hna : ¬ OneTailAsymmetric χ := by
    rintro ⟨j, hj, hjM, hne⟩
    exact hBal ⟨(j : ℤ), by exact_mod_cast hj, by exact_mod_cast hjM, hne⟩
  rcases MarkedInner.isOrdinary_iff_case.mp hord with hca | hcb
  · obtain ⟨ψ, h1, h2, -⟩ := hlow F H χ s t hχ hH hs hI hW hca hph ⟨hsw, ht⟩ hna
    exact ⟨ψ, h1, h2⟩
  · obtain ⟨hmin, hD, hat, -, hw, hcaseA, hleg, hPh⟩ := ordinary_vv_source_frame hχ hcb hW hph
    have hanti : cellSchur (antitranspose F) = cellSchur (antitranspose H) :=
      (ordinary_antitranspose_whole_eq_iff F H).mpr hs
    have hna' : ¬ OneTailAsymmetric χ.at := by
      rintro ⟨j, hj, hjM, hne⟩
      exact hna ⟨j, hj, by rw [← hD]; exact hjM, by rw [← hD]; exact hne⟩
    have hI' : SkewRibbonPeriod.interior χ.at.D = ∅ := by rw [hD]; exact hI
    obtain ⟨ψ, hproper, hChart, hWψ⟩ := hlow (antitranspose F) (antitranspose H) χ.at s t hmin
      (isConnectedSkew_antitranspose hH) hanti hI' hleg.2 hcaseA hPh
      ⟨by rw [hw]; exact hsw, ht⟩ hna'
    have hηH := FoldSupplied.at_chartOf hproper hChart
    rw [antitranspose_antitranspose] at hηH
    exact ⟨ψ.at, hproper.at hWψ, hηH⟩

/-- **The empty-interior topology exit, from the split-zero sector and the mixed exit.**
Remaining inputs: `tts_RibbonOrdinarySplitZeroLowerHHExit` and `RibbonMixedChartExit`. -/
theorem topologyChartExitAt_empty_of_splitZero_mixed (n : ℕ)
    (hsz : tts_RibbonOrdinarySplitZeroLowerHHExit) (hmix : RibbonMixedChartExit) :
    TopologyChartExitAt n .empty :=
  topologyChartExitAt_empty_of_balanced_mixed n (ribbonOrdinaryTwoTailBalancedExit_of_splitZero hsz)
    hmix

end SkewRestorationBash
