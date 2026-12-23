/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryOneTailCase
import SkewRestorationBash.OrdinaryAsymmetricChart

/-!
# The ordinary two-tail case of a positive-width mark

The ordinary two-tail case splits by whether some reflected pair of coarse source steps
differs.  With an asymmetric pair, the chart is assembled from the actual private boards and the
two literal caps; the proof closes when no reflected pair is a double zero, or when the native
zero board is connected spanning.  Without an asymmetric pair the branch is the balanced
family.  This file states the three exit obligations and the reduction of the two-tail exit to
them.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- Some reflected pair of coarse source steps differs. -/
def OrdinaryTwoTailAsymmetric (χ : Chart) : Prop :=
  ∃ j : ℤ, 0 < j ∧ j < span χ.D ∧
    ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j

/-- No reflected pair of coarse source steps is a double zero. -/
def OrdinaryTwoTailNoDoubleZero (χ : Chart) : Prop :=
  ∀ j : ℤ, 0 < j → j < span χ.D →
    ordinarySourceLiveBit χ.D j = true ∨ ordinarySourceLiveBit (rotate χ.D) j = true

/-- The chart obligation of the ordinary two-tail case. -/
def RibbonOrdinaryTwoTailChartExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinary → χ.ω.HasLowerTail → χ.ω.HasUpperTail →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The asymmetric part of the obligation. -/
def RibbonOrdinaryTwoTailAsymmetricExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinary → χ.ω.HasLowerTail → χ.ω.HasUpperTail →
    OrdinaryTwoTailAsymmetric χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The balanced part of the obligation: every reflected pair of coarse steps agrees. -/
def RibbonOrdinaryTwoTailBalancedExit : Prop :=
  ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
    cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → χ.ω.W.Nonempty →
    χ.ω.IsOrdinary → χ.ω.HasLowerTail → χ.ω.HasUpperTail →
    ¬ OrdinaryTwoTailAsymmetric χ →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H

/-- The two-tail exit is the asymmetric exit together with the balanced exit. -/
theorem ribbonOrdinaryTwoTailChartExit_of_split (ha : RibbonOrdinaryTwoTailAsymmetricExit)
    (hb : RibbonOrdinaryTwoTailBalancedExit) : RibbonOrdinaryTwoTailChartExit := by
  intro F H χ hχ hH hs hI hW ho hl hu
  by_cases h : OrdinaryTwoTailAsymmetric χ
  · exact ha F H χ hχ hH hs hI hW ho hl hu h
  · exact hb F H χ hχ hH hs hI hW ho hl hu h

/-- The exit holds whenever the mate is a translate of the source: the source-minimal chart
itself is a proper legal chart of it. -/
theorem exit_of_translate {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hT : ∃ u, H = translate u F) : ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨u, hu⟩ := hT
  obtain ⟨v, hv⟩ := hχ.2.1
  exact ⟨χ, hχ.1, u + v, by rw [hu, hv, translate_translate]⟩

end SkewRestorationBash
