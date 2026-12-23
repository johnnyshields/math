-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/LineSeam.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/LineSeam.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/LineSeam.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.FrameWindows
import SkewRibbonPeriod.Empty.CoincidentFrameLine

/-!
# Period rigidity over the coincident line statements

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:main` and its proof in section "Finite
synchronization and the legal gcd chart" (`sec:fold`, "Completion of period rigidity").

`period_rigidity_seam_lines` is `period_rigidity_seam_capWindows` with the one-coincident frame
and the two-coincident split reduced to their line statements (`oneCoincidentFrame_of_line`,
`twoCoincidentSplit_of_line`): the coincident-side outer of a one-coincident comparison is a line,
and in a two-coincident comparison the larger-period outer is a line or splits off a line factor.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:main`** over the seam reduction, with the coincident inputs reduced to the line
statements of `lem:one-coincident-entry` and `lem:mark-pair`. -/
theorem period_rigidity_seam_lines (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hL1 : OneCoincidentLine) (hL2 : TwoCoincidentLine)
    (hE : IndicatorSeamEquality) (hR : CounterpartRibbonLineTwo)
    (hSync : ClockSynchronization) (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_seam_capWindows hRC hNL (oneCoincidentFrame_of_line hL1)
    (twoCoincidentSplit_of_line hL2) hE hR hSync hCW hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
