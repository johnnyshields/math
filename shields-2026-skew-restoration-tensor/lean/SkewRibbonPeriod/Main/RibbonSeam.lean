-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/RibbonSeam.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/RibbonSeam.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/RibbonSeam.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.CoincidentSeam
import SkewRibbonPeriod.Reduction.Classification.RibbonClassificationProof

/-!
# Period rigidity with the ribbon classification proved

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:main` and its proof in section "Finite
synchronization and the legal gcd chart" (`sec:fold`, "Completion of period rigidity"), together
with the ribbon-parent sentence of `sec:descent`.

`period_rigidity_ribbon` is `period_rigidity_clock` with the classification of ribbon Schur
equality proved (`ribbonClassification`) rather than cited.  The remaining inputs are the noncell
core lift and the cap window filter of `prop:clocks`.

**Differs from the paper's route.**  The paper cites the classification of ribbon Schur equality
by composition-factor reversal \[Billera--Thomas--van Willigenburg\]; here it is derived from the
factor-reversal generation of ribbon classes and source-minimal domination.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`thm:main`** with the ribbon classification, every coincident input and the clock
synchronization proved. -/
theorem period_rigidity_ribbon (hNL : NoncellCoreLift) (hCW : CapWindowFilter)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity_clock ribbonClassification hNL hCW hJ hline hs hn hF hH hpq hD

/-- **Period agreement for a ribbon parent**, unconditionally. -/
theorem ribbonPeriodAgreement' : RibbonPeriodAgreement :=
  ribbonPeriodAgreement ribbonClassification

end SkewRibbonPeriod
