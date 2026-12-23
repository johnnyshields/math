-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/FrameWindows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/FrameWindows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/FrameWindows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.CapFilter
import SkewRibbonPeriod.Reduction.ReductionFrame
import SkewRibbonPeriod.Empty.ZeroRemainderFrame
import SkewRibbonPeriod.Aligned.AlignedAssembly

/-!
# Period rigidity over the zero-remainder frame and the cap windows

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:main` and its proof in section "Finite
synchronization and the legal gcd chart" (`sec:fold`, "Completion of period rigidity").

Both zero-remainder clauses of `prop:zero-remainder` are taken from the one frame statement
(`zeroRemainderOneEmpty_of_frame`, `zeroRemainderLines_of_frame`), and the scalar synchronization
from the cap window filter (`capFilterStatement_of_windows`).
`period_rigidity_frame_capWindows` runs over the two coincident entries;
`period_rigidity_seam_frame_capWindows` over `reduction_of_lift_seam_frame`, whose indicator input
is the seam equality.  `period_rigidity_seam_capWindows` and `period_rigidity_entries_capWindows`
discharge the frame by `zeroRemainderFrame`, from the cited ribbon classification and aligned
reconstruction through the noncell core lift.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:main`** over the coincident entries, with both zero-remainder clauses from the frame and
the cap signs reduced to the window filter. -/
theorem period_rigidity_frame_capWindows (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hZ : ZeroRemainderFrame) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_capWindows hRC hNL (zeroRemainderOneEmpty_of_frame hZ)
    (zeroRemainderLines_of_frame hZ) hTwo hOne hSync hCW hJ hline hs hn hF hH hpq hD

/-- **`thm:main`** over `reduction_of_lift_seam_frame`, with the cap signs reduced to the window
filter. -/
theorem period_rigidity_seam_frame_capWindows (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hZ : ZeroRemainderFrame) (hFr : OneCoincidentFrame)
    (hT : TwoCoincidentSplit) (hE : IndicatorSeamEquality) (hR : CounterpartRibbonLineTwo)
    (hSync : ClockSynchronization) (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period := by
  rcases hpq.lt_or_eq with hlt | heq
  · exfalso
    have c : Comparison n F H χ χ' := ⟨hJ, hline, hs, hn, hF, hH, hlt, hD⟩
    exact hard_domain_exit (phaseConfinementWords_of_wholeParentP wholeParentP)
      (scalarSynchronization_of_capSigns
        (capShiftSigns_of_profile capProfileStatement (capFilterStatement_of_windows hCW))) c
      (reduction_of_lift_seam_frame hNL hRC hZ hFr hT hE hR hSync c)
  · exact heq.symm

/-- **`thm:main`** over `reduction_of_lift_seam_frame`, with the zero-remainder frame discharged and
the cap signs reduced to the window filter. -/
theorem period_rigidity_seam_capWindows (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hFr : OneCoincidentFrame)
    (hT : TwoCoincidentSplit) (hE : IndicatorSeamEquality) (hR : CounterpartRibbonLineTwo)
    (hSync : ClockSynchronization) (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_seam_frame_capWindows hRC hNL
    (zeroRemainderFrame hRC (aligned_reconstruction_of_lift hNL)) hFr hT hE hR hSync hCW
    hJ hline hs hn hF hH hpq hD

/-- **`thm:main`** over the coincident entries, with the zero-remainder frame discharged and the cap
signs reduced to the window filter. -/
theorem period_rigidity_entries_capWindows (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_frame_capWindows hRC hNL
    (zeroRemainderFrame hRC (aligned_reconstruction_of_lift hNL)) hTwo hOne hSync hCW
    hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
