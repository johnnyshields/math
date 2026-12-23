-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/IndicatorCapSigns.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/IndicatorCapSigns.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/IndicatorCapSigns.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.ScalarPrivate
import SkewRibbonPeriod.Main.RibbonLineTwo
import SkewRibbonPeriod.Reduction.ReductionEmpty

/-!
# Period rigidity over the whole indicator and the cap signs

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:main` and its proof in section "Finite
synchronization and the legal gcd chart" (`sec:fold`, "Completion of period rigidity").

`period_rigidity_indicator_capSigns` is `thm:main` with `thm:reduction` taken from
`reduction_of_lift_indicator_empty` (the empty exit discharged by `emptyExit`, the band class
reduced to the whole indicator) and `thm:scalar-synchronization` reduced to the cap signs
(`scalarSynchronization_of_capSigns`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:scalar-synchronization`**, reduced to the cap signs. -/
theorem scalarSynchronization_of_capSigns (h : CapShiftSigns) : ScalarSynchronization :=
  scalarSynchronization_of_oneWord (oneWordSynchronization_of_signs (shiftSumSigns_of_cap h))

/-- **`thm:main`** over the whole-indicator reduction, with the empty exit discharged and the scalar
synchronization reduced to the cap signs. -/
theorem period_rigidity_indicator_capSigns (hRC : RibbonClassification) (hNL : NoncellCoreLift)
    (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hFr : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hW : IndicatorWhole)
    (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    (hCS : CapShiftSigns)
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
      (scalarSynchronization_of_capSigns hCS) c
      (reduction_of_lift_indicator_empty hNL hRC hZ1 hZ2 hFr hT hW hR hSync c)
  · exact heq.symm

end SkewRibbonPeriod
