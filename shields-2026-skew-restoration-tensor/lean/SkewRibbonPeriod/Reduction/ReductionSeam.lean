-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ReductionSeam.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ReductionSeam.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ReductionSeam.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.IndicatorCuts
import SkewRibbonPeriod.Reduction.ReductionEmpty

/-!
# The reduction with the whole indicator reduced to the indicator seam equality

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:reduction`, with `IndicatorWhole`
(`lem:one-coincident-entry`, "Choose any class that occurs.  Its indicator has a cut, so it is the
whole column") supplied by `indicatorWhole_of_seam` from the indicator seam equality alone: the
`A`-periodicity of the class positions of the source and the coprime-period rigidity of the ribbon
coarsening polynomial are proved.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:reduction`**, with the empty exit discharged and the whole indicator reduced to the
indicator seam equality. -/
theorem reduction_of_lift_seam_empty (hLift : NoncellCoreLift) (hRC : RibbonClassification)
    (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hE : IndicatorSeamEquality)
    (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_lift_indicator_empty hLift hRC hZ1 hZ2 hF hT (indicatorWhole_of_seam hE) hR
    hSync c

end SkewRibbonPeriod
