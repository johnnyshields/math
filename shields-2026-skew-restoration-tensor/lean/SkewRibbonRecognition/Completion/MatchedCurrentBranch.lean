-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MatchedCurrentBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MatchedCurrentBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MatchedCurrentBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.MatchedCurrentOfInputs
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastFinal
import SkewRibbonRecognition.Completion.BranchInputs

/-!
# `CurrentEq` at a branch context: the empty-upper exclusion is proved

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation` ("a mixed finer with an
empty upper is already disposed of by `rt:mixed-empty`").

`rt:mixed-empty` is the branch input `MixedEmptyUpper`: at a mixed finer with `w = 0` the
prescribed fiber holds.  It is proved (`mixedEmptyUpper_proved`).  So in a branch context where the
prescribed fiber fails, a mixed finer has `w ≠ 0`, and an empty overlap forces width zero.

* `not_mixed_empty_of_branch`: `¬ MainFiber H χ` and `BranchCtx` give `¬ (ω0.W = ∅ ∧ mixed)` for
  any mark of the original width.
* `currentEq_of_matched_branch`: `currentEq_of_matched_inputs` with that exclusion discharged.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem not_mixed_empty_of_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) {ω0 : MarkedInner}
    (hw : ω0.width = L.w) : ¬ (ω0.W = ∅ ∧ L.μ.case.IsMixed) := by
  rintro ⟨hW, hmix⟩
  have h0 : L.w = 0 := by rw [← hw]; exact MarkedInner.width_eq_zero_of_eq_empty hW
  exact hmf (mixedEmptyUpper_proved n F H χ ψ L hb hmix h0)

theorem currentEq_of_matched_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) (ω0 : MarkedInner) (hl : ω0.IsLegal)
    (hE0 : ω0.E = SkewGluing.normalize L.E) (hw : ω0.width = L.w)
    (hU0 : (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).IsLegal)
    (hC : cellSchur (twoCopy ω0) =
      cellSchur (twoCopy (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case))) :
    CurrentEq L :=
  currentEq_of_matched_inputs L ω0 hl hE0 hw hU0 hC (not_mixed_empty_of_branch hb hmf hw)

end SkewRibbonRecognition
