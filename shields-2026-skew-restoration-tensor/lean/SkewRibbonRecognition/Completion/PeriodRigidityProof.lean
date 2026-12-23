-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PeriodRigidityProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PeriodRigidityProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PeriodRigidityProof.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Statements
import SkewRibbonPeriod.Main.PeriodRigidityUnconditional

/-!
# Ribbon-outer period rigidity, proved

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction" (`sec:reduction`), the period-rigidity input of `thm:recognition`.

`periodRigidity` is `PeriodRigidity`: the companion theorem
`SkewRibbonPeriod.period_rigidity_unconditional` applied to original charts, whose outer is a
ribbon and so has empty interior.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewRibbonPeriod

/-- **Ribbon-outer period rigidity** for original charts. -/
theorem periodRigidity : PeriodRigidity := by
  intro n F H χ ψ h
  refine SkewRibbonPeriod.period_rigidity_unconditional h.joint h.noLine h.schur h.area h.minF h.minH
    h.periods ?_
  exact (interior_eq_empty_iff_card_eq_span h.ribbon.1.1).2 h.ribbon.2

end SkewRibbonRecognition
