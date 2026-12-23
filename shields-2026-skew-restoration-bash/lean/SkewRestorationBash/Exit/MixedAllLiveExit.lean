/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedAllLiveBalanced

/-!
# The chart exit of the all-live shape from the band decomposition

`MixedAllLiveDecomposition` gives the marked return (through the three band statements,
`mixed_all_live_return`), and with `MixedAllLiveUnitExcluded` the balanced private stationarity
(`mixedAllLiveBalanced_of_decomposition`) on the all-live shape, so
`mixedAllLiveExit_of_decomposition` is the chart exit of every chart of that shape from the two.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction

/-- **The chart exit of the all-live shape from the band decomposition.** -/
theorem mixedAllLiveExit_of_decomposition (hD : MixedAllLiveDecomposition)
    (hunit : MixedAllLiveUnitExcluded)
    {F H : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hmix : RibbonMixedCase χ) (hP : MixedAllLiveShape χ) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H :=
  ribbon_mixed_exit_of_shape (mixed_all_live_return (mixedAllLiveBands_of_decomposition hD))
    (mixedAllLiveBalanced_of_decomposition hD hunit) hχ hH hs hI hmix hP

end SkewRestorationBash
