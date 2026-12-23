/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpDirect
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymChain4
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailAsymmetricAssembly
import SkewRestorationBash.Exit.RibbonOrdinaryOneTailAssembly

/-!
# The asymmetric two-tail exit, spanning zero board and no double-zero pair

Sector: the native zero board of the mark in its HH frame spans, and no reflected pair of coarse
source steps is a double zero.  The chart of the mate follows from the pin words of
`tts_pin_words_no_double_zero`; attachment case (b) passes through antitransposition exactly as in
the nonspanning sector.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The native zero board of the mark in its HH frame spans. -/
def HHFrameZeroSpanning (ω : MarkedInner) (s t : ℤ) : Prop :=
  (ω.case = .a → OrdinaryZeroSpans ω.W s t) ∧ (ω.case = .b → OrdinaryZeroSpans ω.anti.W s t)

/-- The lower-HH exit with a spanning zero board and no double-zero pair
(superseded by the all-inventory exit; kept as the narrower statement). -/
def tts_RibbonOrdinaryLowerHHNoDoubleZeroExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart) (s t : ℤ), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.case = .a → χ.ω.IsPhases s t → TwoTailSectorSp χ.ω s t → OneTailAsymmetric χ →
    OrdinaryTwoTailNoDoubleZero χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.ω.W.Nonempty ∧
      ψ.period = (χ.ω.period.toNat : ℤ)

/-- **The lower-HH exit, spanning zero board and no double-zero pair**
(superseded by the all-inventory exit; kept as the narrower statement). -/
theorem tts_lowerHH_no_double_zero : tts_RibbonOrdinaryLowerHHNoDoubleZeroExit := by
  intro F H χ s t hχ hH hEq hI hW hHH hph hTT hAsym hnd
  obtain ⟨j, hj, hjM, hAs⟩ := hAsym
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨v, hv⟩ := hχ.2.1
  have ht : F = translate v (χ.ω.compose χ.D) := hv
  have hc : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    (Chart.isSourceMinimal_translate_iff χ (χ.ω.compose χ.D) v).mp (by rwa [← ht])
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rwa [ht, cellSchur_translate] at hEq
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := hω.1.isConnectedSkew_compose hχ.1.1
  have hNH : span H = (span H - 1) + 1 := by have := span_pos hH; omega
  have hNF₀ : span (χ.ω.compose χ.D) = (span H - 1) + 1 := by
    rw [span_eq_of_cellSchur_eq hF₀ hH hEq₀]; exact hNH
  exact tts_ordinary_one_tail_chart_of_pin_words_nonempty hχ hW hHH hI hH hEq hph hTT hTT.1 hj hjM
    hAs (tts_pin_words_no_double_zero hc hW hHH hI hH hEq₀ hph hTT hF₀ hNF₀ hNH hj hjM hAs
      (fun k hk hkM => hnd k (by exact_mod_cast hk) (by exact_mod_cast hkM)))

/-- The asymmetric exit restricted to a spanning zero board in the HH frame and no double-zero
pair. -/
def RibbonOrdinaryTwoTailAsymmetricSpanningNoDoubleZeroExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinary → χ.ω.HasLowerTail → χ.ω.HasUpperTail →
    OrdinaryTwoTailAsymmetric χ → OrdinaryTwoTailNoDoubleZero χ →
    ∀ s t : ℤ, χ.ω.IsPhases s t → HHFrameZeroSpanning χ.ω s t →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- **The spanning asymmetric exit with no double-zero pair**
(superseded by the all-inventory exit; kept as the narrower statement). -/
theorem tts_ribbonOrdinaryTwoTailAsymmetricSpanningNoDoubleZeroExit :
    RibbonOrdinaryTwoTailAsymmetricSpanningNoDoubleZeroExit := by
  intro F H χ hχ hH hs hI hW hord hl hu hAsym hnd s t hph hspan
  have hlow := tts_lowerHH_no_double_zero
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hsw : s < χ.ω.widthZ := (MarkedInner.hasLowerTail_iff hph).mp hl
  have ht : 0 < t := (MarkedInner.hasUpperTail_iff hph).mp hu
  obtain ⟨j, hj, hjM, hne⟩ := hAsym
  lift j to ℕ using hj.le
  have hAs : OneTailAsymmetric χ := ⟨j, by exact_mod_cast hj, by exact_mod_cast hjM, hne⟩
  rcases MarkedInner.isOrdinary_iff_case.mp hord with hca | hcb
  · have hTT : TwoTailSectorSp χ.ω s t := ⟨hsw, ht, hspan.1 hca⟩
    obtain ⟨ψ, h1, h2, -⟩ := hlow F H χ s t hχ hH hs hI hW hca hph hTT hAs hnd
    exact ⟨ψ, h1, h2⟩
  · obtain ⟨hmin, hD, hat, -, hw, hcaseA, hleg, hPh⟩ := ordinary_vv_source_frame hχ hcb hW hph
    have hanti : cellSchur (antitranspose F) = cellSchur (antitranspose H) :=
      (ordinary_antitranspose_whole_eq_iff F H).mpr hs
    have hTT : TwoTailSectorSp χ.at.ω s t := by
      refine ⟨by rw [hw]; exact hsw, ht, ?_⟩
      rw [hat]
      exact hspan.2 hcb
    have hAs' : OneTailAsymmetric χ.at := by
      obtain ⟨j', hj', hjM', hne'⟩ := hAs
      exact ⟨j', hj', by rw [hD]; exact hjM', by rw [hD]; exact hne'⟩
    have hI' : SkewRibbonPeriod.interior χ.at.D = ∅ := by rw [hD]; exact hI
    have hnd' : OrdinaryTwoTailNoDoubleZero χ.at := by
      intro k hk0 hkM
      rw [hD] at hkM ⊢
      exact hnd k hk0 hkM
    obtain ⟨ψ, hproper, hChart, hWψ, -⟩ := hlow (antitranspose F) (antitranspose H) χ.at s t hmin
      (isConnectedSkew_antitranspose hH) hanti hI' hleg.2 hcaseA hPh hTT hAs' hnd'
    have hηH := FoldSupplied.at_chartOf hproper hChart
    rw [antitranspose_antitranspose] at hηH
    exact ⟨ψ.at, hproper.at hWψ, hηH⟩

end SkewRestorationBash
