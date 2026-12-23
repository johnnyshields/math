/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/RouteFinalSums.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.RouteFinal
import SkewRestorationClock.Domino.SelInclSums
import SkewRestorationClock.Domino.HeadLayoutAssembly

/-!
# `thm:pitch` with the spanning case of `RibbonSelIncl` from the sum comparison

Formalizes `shields-2026-skew-restoration-clock.tex`, «Marked compositions of Schur-equivalent
skew diagrams at a given pitch» (`thm:pitch`, `lem:transverse`, `prop:spanning`).

`ribbonSelIncl_of_sums_final` proves `RibbonSelIncl` from `RibbonSplitRest` alone, by the sum
comparison of `lem:transverse`; neither the swap of the reference with a source head nor
`RibbonOrientation` is used.  The route inputs of `thm:pitch` are therefore `RibbonSplitRest`,
`NonribbonPrivate`, `NonribbonThinIncl` and `NonribbonHeadLayoutP`
(`CellSandwichInput` and `FreeHeadsBetweenInput` for the last).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

/-- **`thm:pitch` from the four route inputs, with `RibbonSplitRest` in place of `RibbonSelIncl`.** -/
theorem thmPitch_of_route_inputs_sums (hr : Domino.RibbonSplitRest) (hP : NonribbonPrivate)
    (hI : NonribbonThinIncl) (hH : NonribbonHeadLayoutP) : ThmPitch :=
  thmPitch_of_route_inputs (Domino.ribbonSelIncl_of_sums_final hr) hP hI hH

/-- **The same with `NonribbonHeadLayoutP` replaced by its two inputs.** -/
theorem thmPitch_of_route_inputs_sums_layout (hr : Domino.RibbonSplitRest)
    (hP : NonribbonPrivate) (hI : NonribbonThinIncl) (hC : Domino.CellSandwichInput)
    (hB : Domino.FreeHeadsBetweenInput) : ThmPitch :=
  Domino.thmPitch_of_route_inputs_layout (Domino.ribbonSelIncl_of_sums_final hr) hP hI hC hB

end SkewRestorationClock.Ribbon
