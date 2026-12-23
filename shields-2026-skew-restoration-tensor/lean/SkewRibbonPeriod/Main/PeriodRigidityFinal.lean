-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/PeriodRigidityFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/PeriodRigidityFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/PeriodRigidityFinal.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.RibbonSeam
import SkewRibbonPeriod.Main.CapWindowFilterFinal

/-!
# Period rigidity with the cap window filter proved

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:main`.

`period_rigidity_final` is `period_rigidity_ribbon` with the cap window filter of `prop:clocks` and
`thm:end-filter` (`capWindowFilter`) supplied, so the only remaining input is the noncell core lift.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:main`** with the ribbon classification and the cap window filter proved; the noncell
core lift is the one named binder. -/
theorem period_rigidity_final (hNL : NoncellCoreLift)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_ribbon hNL capWindowFilter hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
