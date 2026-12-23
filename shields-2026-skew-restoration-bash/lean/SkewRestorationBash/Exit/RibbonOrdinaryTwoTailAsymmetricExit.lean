/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailAsymmetricAssembly
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpExitAll

/-!
# The asymmetric two-tail exit

A chart with both tails and an asymmetric reflected pair has the native zero board of the mark in
its HH frame spanning or not.  The nonspanning sector is
`tt_ribbonOrdinaryTwoTailAsymmetricNonspanningExit`; the spanning sector, double zeros included, is
`tts_ribbonOrdinaryTwoTailAsymmetricSpanningExit`.  The phases \((s,t)\) of the mark exist because
the mark is legal and nonempty.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The asymmetric two-tail exit, with the period of the returned chart. -/
def RibbonOrdinaryTwoTailAsymmetricExitPeriod : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinary → χ.ω.HasLowerTail → χ.ω.HasUpperTail →
    OrdinaryTwoTailAsymmetric χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = (χ.ω.period.toNat : ℤ)

/-- **The asymmetric two-tail exit, with the period of the returned chart.** -/
theorem ribbonOrdinaryTwoTailAsymmetricExitPeriod : RibbonOrdinaryTwoTailAsymmetricExitPeriod := by
  intro F H χ hχ hH hs hI hW hord hl hu hAsym
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  rcases MarkedInner.isOrdinary_iff_case.mp hord with hca | hcb
  · by_cases hsp : OrdinaryZeroSpans χ.ω.W s t
    · exact tts_ribbonOrdinaryTwoTailAsymmetricSpanningExitPeriod F H χ hχ hH hs hI hW hord hl hu
        hAsym s t hph ⟨fun _ => hsp, fun h => absurd (hca.symm.trans h) (by decide)⟩
    · exact tt_ribbonOrdinaryTwoTailAsymmetricNonspanningExitPeriod F H χ hχ hH hs hI hW hord hl
        hu hAsym s t hph ⟨fun _ => hsp, fun h => absurd (hca.symm.trans h) (by decide)⟩
  · by_cases hsp : OrdinaryZeroSpans χ.ω.anti.W s t
    · exact tts_ribbonOrdinaryTwoTailAsymmetricSpanningExitPeriod F H χ hχ hH hs hI hW hord hl hu
        hAsym s t hph ⟨fun h => absurd (hcb.symm.trans h) (by decide), fun _ => hsp⟩
    · exact tt_ribbonOrdinaryTwoTailAsymmetricNonspanningExitPeriod F H χ hχ hH hs hI hW hord hl
        hu hAsym s t hph ⟨fun h => absurd (hcb.symm.trans h) (by decide), fun _ => hsp⟩

/-- **The asymmetric two-tail exit.** -/
theorem ribbonOrdinaryTwoTailAsymmetricExit : RibbonOrdinaryTwoTailAsymmetricExit := by
  intro F H χ hχ hH hs hI hW hord hl hu hAsym
  obtain ⟨ψ, h1, h2, -⟩ := ribbonOrdinaryTwoTailAsymmetricExitPeriod F H χ hχ hH hs hI hW hord hl
    hu hAsym
  exact ⟨ψ, h1, h2⟩

end SkewRestorationBash
