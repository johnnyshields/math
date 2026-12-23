-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ReductionEmpty.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ReductionEmpty.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ReductionEmpty.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.BandSingle
import SkewRibbonPeriod.Empty.SeamExit

/-!
# The reduction with the empty exit discharged

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:reduction`, with `EmptyExit` supplied by
`emptyExit` (`prop:empty-exit`) from the cited ribbon classification.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:reduction`**, with the empty exit discharged, aligned reconstruction reduced to the
noncell core lift, and the marked class to the band class. -/
theorem reduction_of_lift_ribbon_line_two_empty (hLift : NoncellCoreLift)
    (hRC : RibbonClassification) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hB : CoincidentBandClass)
    (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_lift_ribbon_line_two hLift hRC (emptyExit hRC) hZ1 hZ2 hF hT hB hR hSync c

/-- **`thm:reduction`**, with the empty exit discharged and the band class reduced to the whole
indicator. -/
theorem reduction_of_lift_indicator_empty (hLift : NoncellCoreLift) (hRC : RibbonClassification)
    (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hW : IndicatorWhole)
    (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_lift_indicator hLift hRC (emptyExit hRC) hZ1 hZ2 hF hT hW hR hSync c

end SkewRibbonPeriod
