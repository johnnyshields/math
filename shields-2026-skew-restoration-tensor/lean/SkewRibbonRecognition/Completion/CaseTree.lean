-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseTree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseTree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseTree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Statements

/-!
# The top-level case split of the equal-period recognition

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`), the case structure.

At equal periods the proof splits on the shape of the original comparison:

* `LiteralBranch`: the second inner is the first, or its transported rotation, up to translation;
  settled by the direct full-mark argument of `sec:reduction`.
* `DominoBranch`: the original outer has at least three cells, or has two cells and the opposite
  domino probe is strictly smaller than the parent (`rt:domino-probe`).
* `NonliteralBranch`: the remaining nonliteral two-copy comparison through the common finer
  source (`rt:lower-landing`, `rt:preprocessing`, `ph:*`, `ge:*`, `rt:self-inner`,
  `rt:mixed-empty`, `rt:empty-cycles`).

`equalPeriod_of_branches` combines the three branches.  Each branch is a proposition that the
owning lane discharges by a theorem of exactly this type.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonPeriod

/-- The second inner equals the first, or its transported rotation, up to translation. -/
def LiteralInner (χ ψ : Chart) : Prop :=
  χ.ω.EquivTranslate ψ.ω ∨ χ.ω.rotate.EquivTranslate ψ.ω

/-- The original comparison has a literal or rotated inner. -/
def LiteralBranch : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    LiteralInner χ ψ → MainFiber H χ

/-- The domino-probe cases of the original outer. -/
def DominoCase (F : Diagram) (χ : Chart) : Prop :=
  3 ≤ χ.D.card ∨ (χ.D.card = 2 ∧ (χ.ω.compose (oppositeDomino χ.D)).card < F.card)

/-- The remaining nonliteral comparison. -/
def NonliteralBranch : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart), OriginalCharts n F H χ ψ → χ.period = ψ.period →
    ¬ LiteralInner χ ψ → ¬ DominoCase F χ → MainFiber H χ

/-- The three branches give the equal-period statement. -/
theorem equalPeriod_of_branches (hl : LiteralBranch) (hd : DominoProbeLarge)
    (hs : DominoProbeSmall) (hn : NonliteralBranch) : EqualPeriodRecognition := by
  intro n F H χ ψ h hp
  by_cases hlit : LiteralInner χ ψ
  · exact hl n F H χ ψ h hp hlit
  by_cases hdom : DominoCase F χ
  · rcases hdom with h3 | ⟨h2, hlt⟩
    · exact hd n F H χ ψ h hp h3
    · exact hs n F H χ ψ h hp h2 hlt
  · exact hn n F H χ ψ h hp hlit hdom

/-- **`thm:recognition`** from period rigidity and the three branches. -/
theorem recognition_of_branches (hp : PeriodRigidity) (hl : LiteralBranch)
    (hd : DominoProbeLarge) (hs : DominoProbeSmall) (hn : NonliteralBranch) : Recognition :=
  recognition_of_equalPeriod hp (equalPeriod_of_branches hl hd hs hn)

end SkewRibbonRecognition
