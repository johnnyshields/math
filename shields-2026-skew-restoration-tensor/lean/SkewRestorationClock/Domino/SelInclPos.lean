/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/SelInclPos.lean (dependency closure of the cell admission)
import SkewRestorationClock.Domino.SelInclGen2
import SkewRestorationClock.Domino.ZeroCornerAssembly
import SkewRestorationClock.Operators.Tied2Alternatives

/-!
# The spanning chain of `RibbonSelIncl` with `RibbonNonspanningInputsPos`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, `sec:heads`).

`RibbonNonspanningInputs` is false (`Operators.not_ribbonNonspanningInputs`).  Its replacement
`Operators.RibbonNonspanningInputsPos` asks the start indicators of the other colors only.  The
spanning branch (a spanning internal head of the mate) never consumes the nonspanning inputs, and
the nonspanning branch consumes only `RibbonNonspanningInputsPos`.

* `ribbonLargestOnceInputs_iff_pos`: `RibbonLargestOnceInputs` is `RibbonNonspanningInputsPos`.
* `ribbonSelIncl_of_zeroCorner_pos`, `ribbonSelIncl_of_splitIds_pos`, `ribbonSelIncl_of_swap_pos`:
  `RibbonSelIncl` from `RibbonZeroCornerIncl`, `RibbonSplitIds`, and `RibbonSwap` with
  `RibbonSplitRest`, each with `RibbonNonspanningInputsPos`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem ribbonLargestOnceInputs_iff_pos :
    RibbonLargestOnceInputs ↔ RibbonNonspanningInputsPos := Iff.rfl

/-- **`RibbonSelIncl` from the zero-corner inclusions and `RibbonNonspanningInputsPos`.** -/
theorem ribbonSelIncl_of_zeroCorner_pos (hzero : RibbonZeroCornerIncl)
    (hin : RibbonNonspanningInputsPos) : RibbonSelIncl :=
  ribbonSelIncl_of_alternatives_pos ribbonSelInclWidthZero
    (ribbonSelInclSpanning_of_zeroCorner hzero) hin

/-- **`RibbonSelIncl` from the identities of the descent and `RibbonNonspanningInputsPos`.** -/
theorem ribbonSelIncl_of_splitIds_pos (h : RibbonSplitIds)
    (hin : RibbonNonspanningInputsPos) : RibbonSelIncl :=
  ribbonSelIncl_of_zeroCorner_pos (ribbonZeroCornerIncl_of_splitIds h) hin

/-- **`RibbonSelIncl` from the matching of the reference, the rest of the identities and
`RibbonNonspanningInputsPos`.** -/
theorem ribbonSelIncl_of_swap_pos (hs : RibbonSwap) (hr : RibbonSplitRest)
    (hin : RibbonNonspanningInputsPos) : RibbonSelIncl :=
  ribbonSelIncl_of_splitIds_pos (ribbonSplitIds_of_swap hs hr) hin

end SkewRestorationClock.Domino
