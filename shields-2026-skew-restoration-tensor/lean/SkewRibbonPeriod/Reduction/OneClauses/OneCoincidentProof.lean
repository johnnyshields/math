-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/OneClauses/OneCoincidentProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/OneClauses/OneCoincidentProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/OneClauses/OneCoincidentProof.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.OneClauses.CounterpartShiftProof
import SkewRibbonPeriod.Reduction.One.BandGeometryND

/-!
# The one-coincident counterpart shift and the one-coincident line

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`, `prop:one-coincident`).

`counterpartShiftOne` is `CounterpartShiftOne` from the wide row form of the counterpart, and
`oneCoincidentLine` is `OneCoincidentLine` from the cited ribbon classification alone.

Conditional on the cited ribbon classification (for `oneCoincidentLine`).  Sorry-free.
-/

namespace SkewRibbonPeriod

/-- **`CounterpartShiftOne`**, unconditionally. -/
theorem counterpartShiftOne : CounterpartShiftOne := counterpartShiftOne_of oneCoincidentWideRow

/-- **`OneCoincidentLine`** from the cited ribbon classification. -/
theorem oneCoincidentLine (hRC : RibbonClassification) : OneCoincidentLine :=
  oneCoincidentLine_of_shift hRC coincidentCounterpartShift

end SkewRibbonPeriod
