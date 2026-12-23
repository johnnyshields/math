-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/PeriodRigidityUnconditional.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/PeriodRigidityUnconditional.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/PeriodRigidityUnconditional.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.PeriodRigidityFinal
import SkewRibbonPeriod.Aligned.LiftSection.PositivePhaseMatchProof
import SkewRibbonPeriod.Aligned.LiftSection.PositiveE2Vanishing
import SkewRibbonPeriod.Aligned.LiftSection.PositiveRatioIndep

/-!
# Period rigidity, unconditional

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:main`.

The noncell core lift of `prop:noncell-realization` follows from the positive phase match
(`positivePhaseMatch`) and the calibration statement, which is proved from the vanishing of the
second-column coefficient (`positiveE2Vanishing`).  So `period_rigidity_unconditional` carries no
hypothesis beyond the joint classification package at smaller areas and the paper's own setting.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The noncell core lift of `prop:noncell-realization`, unconditional. -/
theorem noncellCoreLift : NoncellCoreLift :=
  noncellCoreLift_of_calibrationT (positiveCalibrationT_of_E2 positiveE2Vanishing)

/-- **`thm:main`**: with `JointBelow n` and the paper's setting, the two periods agree. -/
theorem period_rigidity_unconditional
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_final noncellCoreLift hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
