/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryAsymLowerHHExit
import SkewRestorationBash.Exit.TwoTailRibbonOrdinaryOneTailAssembly
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCase
import SkewRestorationBash.Exit.RibbonOrdinaryOneTailAssembly

/-!
# The asymmetric two-tail exit, nonspanning-zero sector

Sector: the native zero board of the mark in its HH frame does not span.  In attachment case (a)
the frame is the mark itself; in case (b) it is the antitransposed mark, since the HH chart of the
antitransposed comparison is the one the chain runs on.  The zero-spanning test is not stable under
antitransposition (the zero board of the antitransposed mark is not the antitransposed zero board),
so the sector is stated on the HH frame.  Tail phases, source bits and the chart's \(D\) are
antitranspose-stable.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The native zero board of the mark in its HH frame does not span. -/
def HHFrameZeroNonspanning (ω : MarkedInner) (s t : ℤ) : Prop :=
  (ω.case = .a → ¬ OrdinaryZeroSpans ω.W s t) ∧ (ω.case = .b → ¬ OrdinaryZeroSpans ω.anti.W s t)

/-- The asymmetric two-tail exit restricted to the nonspanning-zero sector, with the period of the
returned chart. -/
def RibbonOrdinaryTwoTailAsymmetricNonspanningExitPeriod : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinary → χ.ω.HasLowerTail → χ.ω.HasUpperTail →
    OrdinaryTwoTailAsymmetric χ → ∀ s t : ℤ, χ.ω.IsPhases s t → HHFrameZeroNonspanning χ.ω s t →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = (χ.ω.period.toNat : ℤ)

theorem tt_ribbonOrdinaryTwoTailAsymmetricNonspanningExitPeriod :
    RibbonOrdinaryTwoTailAsymmetricNonspanningExitPeriod := by
  intro F H χ hχ hH hs hI hW hord hl hu hAsym s t hph hnon
  have hlow := tt_ordinary_one_tail_lowerHH_exit
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hsw : s < χ.ω.widthZ := (MarkedInner.hasLowerTail_iff hph).mp hl
  have ht : 0 < t := (MarkedInner.hasUpperTail_iff hph).mp hu
  obtain ⟨j, hj, hjM, hne⟩ := hAsym
  lift j to ℕ using hj.le
  have hAs : OneTailAsymmetric χ := ⟨j, by exact_mod_cast hj, by exact_mod_cast hjM, hne⟩
  rcases MarkedInner.isOrdinary_iff_case.mp hord with hca | hcb
  · have hTT : TwoTailSector χ.ω s t := ⟨hsw, ht, hnon.1 hca⟩
    obtain ⟨ψ, h1, h2, -, h4⟩ := hlow F H χ s t hχ hH hs hI hW hca hph hTT hAs
    exact ⟨ψ, h1, h2, h4⟩
  · obtain ⟨hmin, hD, hat, -, hw, hcaseA, hleg, hPh⟩ := ordinary_vv_source_frame hχ hcb hW hph
    have hanti : cellSchur (antitranspose F) = cellSchur (antitranspose H) :=
      (ordinary_antitranspose_whole_eq_iff F H).mpr hs
    have hTT : TwoTailSector χ.at.ω s t := by
      refine ⟨by rw [hw]; exact hsw, ht, ?_⟩
      rw [hat]
      exact hnon.2 hcb
    have hAs' : OneTailAsymmetric χ.at := by
      obtain ⟨j', hj', hjM', hne'⟩ := hAs
      exact ⟨j', hj', by rw [hD]; exact hjM', by rw [hD]; exact hne'⟩
    have hI' : SkewRibbonPeriod.interior χ.at.D = ∅ := by rw [hD]; exact hI
    obtain ⟨ψ, hproper, hChart, hWψ, hper⟩ := hlow (antitranspose F) (antitranspose H) χ.at s t hmin
      (isConnectedSkew_antitranspose hH) hanti hI' hleg.2 hcaseA hPh hTT hAs'
    have hηH := FoldSupplied.at_chartOf hproper hChart
    rw [antitranspose_antitranspose] at hηH
    have hperχ : χ.at.ω.period = χ.ω.period := Chart.at_period χ
    exact ⟨ψ.at, hproper.at hWψ, hηH, by rw [Chart.at_period, hper, hperχ]⟩

/-- The asymmetric two-tail exit restricted to the nonspanning-zero sector. -/
def RibbonOrdinaryTwoTailAsymmetricNonspanningExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinary → χ.ω.HasLowerTail → χ.ω.HasUpperTail →
    OrdinaryTwoTailAsymmetric χ → ∀ s t : ℤ, χ.ω.IsPhases s t → HHFrameZeroNonspanning χ.ω s t →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

theorem tt_ribbonOrdinaryTwoTailAsymmetricNonspanningExit :
    RibbonOrdinaryTwoTailAsymmetricNonspanningExit := by
  intro F H χ hχ hH hs hI hW hord hl hu hAsym s t hph hnon
  obtain ⟨ψ, h1, h2, -⟩ := tt_ribbonOrdinaryTwoTailAsymmetricNonspanningExitPeriod F H χ hχ hH hs
    hI hW hord hl hu hAsym s t hph hnon
  exact ⟨ψ, h1, h2⟩

end SkewRestorationBash
