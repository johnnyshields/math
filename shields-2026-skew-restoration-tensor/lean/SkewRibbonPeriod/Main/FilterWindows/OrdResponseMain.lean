-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FilterWindows/OrdResponseMain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FilterWindows/OrdResponseMain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FilterWindows/OrdResponseMain.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FilterWindows.HallRevMain
import SkewRibbonPeriod.Main.FilterWindows.TemplateEnds
import SkewRibbonPeriod.Main.Filter.CapHighScalar
import SkewRibbonPeriod.Main.FilterColumn.ColumnReduction
import SkewRibbonPeriod.Main.Filter.OrdResponseReduction
import SkewRibbonPeriod.Main.FilterMixed.MixedEFinal

/-!
# `OrdResponse`, unconditionally

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`eq:cap-high`, `prop:clocks`).

Type compatibility and the Boolean state give the row and column high equations; these give the
constant responses, and the ordinary response follows.  The cap window filter then depends on
`MixedBoolean` alone.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- **`OrdResponse`, unconditionally.** -/
theorem ordResponse : OrdResponse :=
  ordResponse_of_const booleanQState
    (rowConstResponse_of_high (rowCapHighEqs_of_type typeCompat booleanQState))
    (columnOrdResponse_of_high booleanQState (columnCapHighEqs_of_type typeCompat booleanQState))

/-- **The cap window filter from `MixedBoolean` alone.** -/
theorem capWindowFilter_of_mixedBoolean (hMB : MixedBoolean) : CapWindowFilter :=
  capWindowFilter_of_typeCompat typeCompat ordResponse hMB

end SkewRibbonPeriod
