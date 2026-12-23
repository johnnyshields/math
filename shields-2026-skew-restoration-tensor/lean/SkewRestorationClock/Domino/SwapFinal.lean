/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SwapFinal.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.SwapOrientation
import SkewRestorationClock.Operators.Tied2AltFinal

/-!
# `RibbonSelIncl` from the orientation of the mate and the identities of the descent

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, `sec:heads`).

`RibbonSelIncl` is the width-zero case (`ribbonSelInclWidthZero`, proved), the nonspanning case
(`ribbonSelInclNonspanning`, proved) and the spanning case `RibbonSelInclSpanning`.
`ribbonSelInclSpanning_of_orientation`: the spanning case from `RibbonOrientation` (the matching
`RibbonSwap` of the reference with a source head, plain or turned) and `RibbonSplitRest` (the
neighbor identity for two nonzero deviations and the two identities `eq:self`).
`ribbonSelIncl_of_orientation_final`: `RibbonSelIncl` from these two inputs alone.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- **The spanning case of `RibbonSelIncl` from `RibbonOrientation` and `RibbonSplitRest`.** -/
theorem ribbonSelInclSpanning_of_orientation (ho : RibbonOrientation) (hr : RibbonSplitRest) :
    RibbonSelInclSpanning :=
  ribbonSelInclSpanning_of_zeroCorner (ribbonZeroCornerIncl_of_splitIds
    (ribbonSplitIds_of_swap (ribbonSwap_of_orientation ho) hr))

/-- **`RibbonSelIncl` from the orientation of the mate and `RibbonSplitRest`.** -/
theorem ribbonSelIncl_of_orientation_final (ho : RibbonOrientation) (hr : RibbonSplitRest) :
    RibbonSelIncl :=
  ribbonSelIncl_of_alternatives_final ribbonSelInclWidthZero
    (ribbonSelInclSpanning_of_orientation ho hr)

end SkewRestorationClock.Domino
