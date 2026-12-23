-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/CapWindowFilterFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/CapWindowFilterFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/CapWindowFilterFinal.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterMixed.MixedBMain
import SkewRibbonPeriod.Main.FilterWindows.HallRevMain
import SkewRibbonPeriod.Main.FilterWindows.OrdResponseMain

/-!
# The cap window filter

Formalizes `shields-2026-skew-ribbon-period.tex`, `prop:clocks` and the cap window filter
(`eq:cap-high`).

`capWindowFilter` is `capWindowFilter_of_typeCompat'` with the type compatibility of
`prop:clocks` (`typeCompat`) and the ordinary response (`ordResponse`) proved.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- **The cap window filter**, unconditionally. -/
theorem capWindowFilter : CapWindowFilter :=
  capWindowFilter_of_typeCompat' typeCompat ordResponse

end SkewRibbonPeriod
