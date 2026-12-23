-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ReductionLift.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ReductionLift.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ReductionLift.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CounterpartCorner
import SkewRibbonPeriod.Aligned.AlignedAssembly

/-!
# The reduction with aligned reconstruction replaced by the noncell core lift

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:reduction`, with `AlignedReconstruction`
supplied by `aligned_reconstruction_of_lift` from `NoncellCoreLift`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:reduction`**, with aligned reconstruction reduced to the noncell core lift, the clock to
the two-coincident ribbon-to-line step, and the marked class to its analytic half. -/
theorem reduction_of_lift_ribbon_line_two (hLift : NoncellCoreLift) (hRC : RibbonClassification)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hB : CoincidentBandClass)
    (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_ribbon_line_two (aligned_reconstruction_of_lift hLift) hRC hEmp hZ1 hZ2 hF hT hB
    hR hSync c

end SkewRibbonPeriod
