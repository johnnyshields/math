-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ReductionFrame.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ReductionFrame.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ReductionFrame.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.ReductionSeam
import SkewRibbonPeriod.Empty.ZeroRemainderWindows

/-!
# The reduction with the two zero-remainder statements from one frame

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:reduction`, with `ZeroRemainderOneEmpty`
and `ZeroRemainderLines` both supplied by the zero-remainder frame (`zeroRemainderOneEmpty_of_frame`,
`zeroRemainderLines_of_frame`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:reduction`**, with the empty exit discharged, the whole indicator reduced to the
indicator seam equality, and the two zero-remainder statements to the zero-remainder frame. -/
theorem reduction_of_lift_seam_frame (hLift : NoncellCoreLift) (hRC : RibbonClassification)
    (hZ : ZeroRemainderFrame) (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit)
    (hE : IndicatorSeamEquality) (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_lift_seam_empty hLift hRC (zeroRemainderOneEmpty_of_frame hZ)
    (zeroRemainderLines_of_frame hZ) hF hT hE hR hSync c

end SkewRibbonPeriod
