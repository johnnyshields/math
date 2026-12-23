-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/RibbonLineTwo.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/RibbonLineTwo.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/RibbonLineTwo.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.WholeParent
import SkewRibbonPeriod.Reduction.ReductionLift

/-!
# Period rigidity over the narrowed coincident inputs

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:main` and its proof in section "Finite
synchronization and the legal gcd chart" (`sec:fold`, "Completion of period rigidity").

`period_rigidity_ribbon_line_two` is `thm:main` with `thm:reduction` taken from
`reduction_of_lift_ribbon_line_two`: the two coincident entries are replaced by the one-coincident
frame, the two-coincident split, the coincident band class and the counterpart ribbon-line input,
and aligned reconstruction by the noncell core lift.  The hard domain is closed by
`hard_domain_exit` with `prop:whole-structure` and `lem:phase-confinement` discharged
(`wholeParentP`, `phaseConfinementWords_of_wholeParentP`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:main`** over the narrowed coincident inputs of `reduction_of_lift_ribbon_line_two`. -/
theorem period_rigidity_ribbon_line_two (hRC : RibbonClassification) (hNL : NoncellCoreLift)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hFr : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hB : CoincidentBandClass)
    (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    (hSS : ScalarSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period := by
  rcases hpq.lt_or_eq with hlt | heq
  · exfalso
    have c : Comparison n F H χ χ' := ⟨hJ, hline, hs, hn, hF, hH, hlt, hD⟩
    exact hard_domain_exit (phaseConfinementWords_of_wholeParentP wholeParentP) hSS c
      (reduction_of_lift_ribbon_line_two hNL hRC hEmp hZ1 hZ2 hFr hT hB hR hSync c)
  · exact heq.symm

end SkewRibbonPeriod
