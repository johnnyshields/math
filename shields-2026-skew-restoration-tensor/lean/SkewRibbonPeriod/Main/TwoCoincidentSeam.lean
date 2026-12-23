-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/TwoCoincidentSeam.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/TwoCoincidentSeam.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/TwoCoincidentSeam.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.LineSeam
import SkewRibbonPeriod.Reduction.Two.TwoSeamStepDistinct
import SkewRibbonPeriod.Reduction.Two.CounterpartSplitExit
import SkewRibbonPeriod.Reduction.One.LinePrimeProof

/-!
# Period rigidity with the two-coincident inputs discharged

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:main` and its proof in section "Finite
synchronization and the legal gcd chart" (`sec:fold`, "Completion of period rigidity"), together
with `lem:mark-pair` and `prop:two-coincident`.

`period_rigidity_two_coincident` is `period_rigidity_seam_lines` with the two-coincident inputs
proved: the larger-period outer is a line or splits off a line factor (`twoCoincidentLine`), the
counterpart outer of a two-coincident source is a line (`counterpartRibbonLineTwo_of`, through
aligned reconstruction, which rests on the noncell core lift), and the one-coincident counterpart
heights (`counterpartHeightsOne`).  The seam equality is assembled from these by
`indicatorSeamEquality_of_parts`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:main`** with the two-coincident split, the two-coincident counterpart line and the
one-coincident counterpart heights proved. -/
theorem period_rigidity_two_coincident (hRC : RibbonClassification)
    (hNL : NoncellCoreLift) (hL1 : OneCoincidentLine)
    (hB1 : CounterpartBandSingleOne) (hS1 : CounterpartShiftOne)
    (hSync : ClockSynchronization) (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  have hR : CounterpartRibbonLineTwo :=
    counterpartRibbonLineTwo_of hRC (aligned_reconstruction_of_lift hNL)
  period_rigidity_seam_lines hRC hNL hL1 (twoCoincidentLine hRC)
    (indicatorSeamEquality_of_parts hR counterpartHeightsOne hB1 hS1) hR hSync hCW
    hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
