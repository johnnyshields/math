-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/MixedRegroupWire.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/MixedRegroupWire.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/MixedRegroupWire.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupFull
import SkewRibbonPeriod.Reduction.CoincidentExits

/-!
# The reduction with `lem:regroup` proved in every case

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`, `thm:reduction`).

`regroupMixed` discharges `RegroupMixed` from `regroupStatement`, and `reduction_of_inputs` is
`thm:reduction` with the coprime, nonline-outer and line-entry exits, the outer-independent
minimality, the marked core and the regrouping all proved.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`lem:regroup`, mixed marks.** -/
theorem regroupMixed : RegroupMixed := fun ω D₁ V B hω _ _ hD₁ hV hl hVB hB =>
  regroupStatement ω D₁ V B hω hD₁ hV hl hVB hB

/-- **`thm:reduction`.**  The remaining inputs are the aligned reconstruction, the cited ribbon
classification, the empty and zero-remainder exits, the two coincident entry statements and the
clock synchronization of `lem:coincident-reader`. -/
theorem reduction_of_inputs (hAR : AlignedReconstruction) (hRC : RibbonClassification)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hTwo : TwoCoincidentEntryStatement) (hOne : CoincidentEntryOfRibbon)
    (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_entries hAR hRC regroupMixed hEmp hZ1 hZ2 hTwo hOne hSync c

end SkewRibbonPeriod
