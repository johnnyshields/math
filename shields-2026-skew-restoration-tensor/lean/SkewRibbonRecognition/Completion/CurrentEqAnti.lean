-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CurrentEqAnti.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CurrentEqAnti.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CurrentEqAnti.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CurrentEqBranch
import SkewRibbonRecognition.Completion.WholeAntitranspose

/-!
# The current equality of the whole antitransposed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation`: at a branch context where
the prescribed fiber fails, the whole antitransposed landing `L.anti` is a landing of the
antitransposed branch context, whose prescribed fiber fails as well; the current equality of
`L.anti` therefore comes from the branch context, as that of `L` does, and not by transporting
the raised trace along the antitranspose.

* `currentEq_anti_of_branch`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem currentEq_anti_of_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) (hW : L.μ.W.Nonempty) :
    CurrentEq (L.anti hW) :=
  currentEq_of_branch (branchCtx_at hb hW) fun h => hmf (mainFiber_of_atChart hb.1.properF h)

end SkewRibbonRecognition
