-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LandingBranchFromFailure.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LandingBranchFromFailure.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LandingBranchFromFailure.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PreprocessingCurrent
import SkewRibbonRecognition.Completion.LandingBranchProducer

/-!
# The branch-context consumers with the current equality supplied

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation` (`ph:current`).

The consumers in `LandingBranchProducer` take `CurrentEq L` as a hypothesis.  In a branch context
where the prescribed fiber fails it is `currentEq_of_branch`, so each consumer needs only the
branch context and `¬ MainFiber H χ`.

* `landingGG_zero_of_branch`, `ordinaryShape_of_landing_branch`, `baselineHyp_of_branch`,
  `baseline_consumer_of_branch`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem landingGG_zero_of_branch (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) (σ : Fin (landingRows L).card) :
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') = 0 :=
  landingGG_zero_of_current hb (currentEq_of_branch hb hmf) hc hph σ

theorem ordinaryShape_of_landing_branch (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) (σ : Fin (landingRows L).card)
    (hI : LandingBranchI L s t σ) : OrdinaryShape L s t σ :=
  ordinaryShape_of_landing_current hb (currentEq_of_branch hb hmf) hc hph σ hI

noncomputable def baselineHyp_of_branch (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) (hδ : 0 < L.δ) :
    BaselineHyp L s t L.μ.period.toNat L.μ.width (natRows L) (natCols L t)
      (landingQ L) (baseBeta L s) (baseTau L s) :=
  baselineHyp_of_current hb (currentEq_of_branch hb hmf) hc hph hδ

theorem baseline_consumer_of_branch (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) {P : Prop}
    (h : ∀ Q β τ : ℕ, τ ≤ 1 →
      EmptyBaselineHyp L s t L.μ.period.toNat L.μ.width (natRows L) (natCols L t) Q β τ → P) :
    P :=
  baseline_consumer_of_current hb (currentEq_of_branch hb hmf) hc hph h

end SkewRibbonRecognition
