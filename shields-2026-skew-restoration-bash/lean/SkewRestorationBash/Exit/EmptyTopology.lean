/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Statement
import SkewRestorationBash.EmptyRibbonEnergy

/-!
# The empty source-interior exit

A source-minimal chart whose outer has empty occupied southeast interior is a ribbon
outer.  When its mark is EMPTY, `empty_ribbon_chart_of_whole` produces the proper legal
chart of every specified mate.  The remaining marks of positive width are isolated as the
single named hypothesis `RibbonPositiveWidthChartExit`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- The ribbon-outer chart obligation at a mark of positive width. -/
def RibbonPositiveWidthChartExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The EMPTY-mark part of the empty-interior exit is unconditional. -/
theorem empty_exit_of_legalEmpty {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hω : χ.ω.IsLegalEmpty) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨ψ, hp, hc, _⟩ := empty_ribbon_chart_of_whole hχ.1 hχ.2.1 hω hI hH hs
  exact ⟨ψ, hp, hc⟩

/-- The empty topology exit reduces to the positive-width ribbon exit. -/
theorem topologyChartExitAt_empty_of_positiveWidth (n : ℕ)
    (hpos : RibbonPositiveWidthChartExit) : TopologyChartExitAt n .empty := by
  intro F H χ hχ hH hs _ hk
  by_cases hW : χ.ω.W = ∅
  · exact empty_exit_of_legalEmpty hχ ⟨hχ.1.2.2.2, hW⟩ hH hs hk
  · exact hpos F H χ hχ hH hs hk (Finset.nonempty_iff_ne_empty.mpr hW)

end SkewRestorationBash
