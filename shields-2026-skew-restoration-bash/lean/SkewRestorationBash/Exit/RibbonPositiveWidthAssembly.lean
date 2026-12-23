/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailClosed
import SkewRestorationBash.Exit.RibbonMixedCase
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCase
import SkewRestorationBash.Exit.EmptyTopology

/-!
# The empty-interior exit from the four positive-width classes

A positive-width mark is mixed, or ordinary with no tail, one tail, or two tails.  The no-tail
class is proved; the exit for empty interior is therefore conditional only on the one-tail,
two-tail and mixed chart obligations.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner

/-- The positive-width ribbon-outer exit, conditional on the one-tail, two-tail and mixed
chart exits. -/
theorem ribbonPositiveWidth_of_tail_cases (hone : RibbonOrdinaryOneTailChartExit)
    (htwo : RibbonOrdinaryTwoTailChartExit) (hmix : RibbonMixedChartExit) :
    RibbonPositiveWidthChartExit := by
  refine ribbonPositiveWidth_of_cases ?_ hmix
  intro F H χ hχ hH hs hI hord
  obtain ⟨hW, hab⟩ := hord
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hordω : χ.ω.IsOrdinary := isOrdinary_iff_case.mpr hab
  rcases χ.ω.positiveWidth_tail_split with hm | hno | h1 | h2
  · exfalso
    exact hordω hm
  · exact ribbonOrdinaryNoTailChartExit_holds F H χ hχ
      (ribbonOrdinaryNoTail_iff.mpr ⟨hω, hno, hI⟩) hH hs
  · exact hone F H χ hχ hH hs hI hW h1
  · obtain ⟨-, hl, hu⟩ := h2
    exact htwo F H χ hχ hH hs hI hW hordω hl hu

/-- The empty-interior topology exit, conditional on the one-tail, two-tail and mixed chart
exits. -/
theorem topologyChartExitAt_empty_of_tail_cases (n : ℕ) (hone : RibbonOrdinaryOneTailChartExit)
    (htwo : RibbonOrdinaryTwoTailChartExit) (hmix : RibbonMixedChartExit) :
    TopologyChartExitAt n .empty :=
  topologyChartExitAt_empty_of_positiveWidth n (ribbonPositiveWidth_of_tail_cases hone htwo hmix)

end SkewRestorationBash
