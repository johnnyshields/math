-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/Statements.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/Statements.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/Statements.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.DominoProbe

/-!
# The statement of ribbon-outer recognition

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, `thm:recognition`).

* `PeriodRigidity` is the ribbon-outer period-rigidity theorem of the companion paper, in the form
  its hypotheses take for original charts: equal periods follow from `p ≥ q`.
* `EqualPeriodRecognition` is the content of `thm:recognition` proved here: at equal periods the
  second diagram lies in the prescribed full fiber.
* `Recognition` is `thm:recognition`.  `recognition_of_equalPeriod` is its first step: period
  rigidity reduces it to the equal-period statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonPeriod

/-- Ribbon-outer period rigidity (`shields-2026-skew-ribbon-period.tex#thm:main`) for the original
charts of `thm:recognition`: the period of the second chart equals that of the first. -/
def PeriodRigidity : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period

/-- The assertion proved here, at equal periods. -/
def EqualPeriodRecognition : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    MainFiber H χ

/-- **`thm:recognition`.**  For original charts of area `n` with `JointBelow n`, the periods
agree and `H ∈ 𝓕(ω, s_D)`. -/
def Recognition : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ →
    χ.period = ψ.period ∧ MainFiber H χ

/-- Period rigidity reduces `thm:recognition` to the equal-period statement. -/
theorem recognition_of_equalPeriod (hp : PeriodRigidity) (he : EqualPeriodRecognition) :
    Recognition := fun n F H χ ψ h => ⟨hp n F H χ ψ h, he n F H χ ψ h (hp n F H χ ψ h)⟩

/-- The domino probe clauses give the equal-period statement when the outer has at least three
cells. -/
theorem equalPeriod_of_large (hd : DominoProbeLarge) (n : ℕ) (F H : Diagram) (χ ψ : Chart)
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) (h3 : 3 ≤ χ.D.card) :
    MainFiber H χ := hd n F H χ ψ h hp h3

end SkewRibbonRecognition
