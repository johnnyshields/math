/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Reduction.Two.TwoCounterpartBands

/-!
# `TwoCoincidentLine` and `CounterpartRibbonLineTwo` from the two seam statements

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`, `eq:two-coincident-counts`, `prop:two-coincident`).

`TwoClassPeriodic` is proved (`twoClassPeriodic`), and the counterpart clause of
`TwoCounterpartBands` is proved off the counterpart's own seams (`two_counterpart_parts`).  What
remains is exactly two statements about the seams, both named: `TwoCounterpartSeamPeriodic` (the
`B`-periodicity of the counterpart class positions at the multiples of `B`) and `TwoSeamLine` (a
class at every source seam makes the outer a line).  `twoCoincidentLine_of_seams` and
`counterpartRibbonLineTwo_of_seams` take the ribbon classification and these two.

Conditional on the cited ribbon classification.  Sorry-free.
-/

namespace SkewRibbonPeriod

/-- **`TwoCoincidentLine`** from the ribbon classification and the two seam statements. -/
theorem twoCoincidentLine_of_seams (hRC : RibbonClassification)
    (hB : TwoCounterpartSeamPeriodic) (hL : TwoSeamLine) : TwoCoincidentLine :=
  twoCoincidentLine_of_clauses hRC twoClassPeriodic (twoCounterpartBands_of hB) hL

/-- **`CounterpartRibbonLineTwo`** from the ribbon classification and the two seam statements. -/
theorem counterpartRibbonLineTwo_of_seams (hRC : RibbonClassification)
    (hB : TwoCounterpartSeamPeriodic) (hL : TwoSeamLine) : CounterpartRibbonLineTwo :=
  counterpartRibbonLineTwo_of_clauses hRC twoClassPeriodic (twoCounterpartBands_of hB) hL

end SkewRibbonPeriod
