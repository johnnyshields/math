-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MatchedTwoCopyEmpty.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MatchedTwoCopyEmpty.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MatchedTwoCopyEmpty.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.MatchedCurrentBranch

/-!
# The equal two-copy Schur functions at an empty original upper

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` ("At `w = 0`, use the
actual horizontal edges: the two selectors have different row counts") and `app:mixed-empty`.

At `w = 0` the original upper and its transfer are the horizontal empty marks of the normalized
sources, and `emptyRow_eq_of_ctx` (an original outer of two cells) gives the equal row-domino
parents of `E` and `U`.

* `twoCopy_eq_of_empty`: the clause `cellSchur (twoCopy ω0) = cellSchur (twoCopy ω1)` of
  `currentEq_of_matched_branch` when `L.w = 0`.
* `currentEq_of_branch_empty`: `CurrentEq L` at an empty original upper from `BranchCtx`, the
  failure of the prescribed fiber, and `preprocessing_with_data`'s mark data.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem twoCopy_eq_of_empty {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (h2 : χ.D.card = 2) (hw0 : L.w = 0) (ω0 : MarkedInner)
    (hl : ω0.IsLegal) (hE0 : ω0.E = SkewGluing.normalize L.E) (hw : ω0.width = L.w)
    (hU0 : (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).IsLegal) :
    cellSchur (twoCopy ω0) =
      cellSchur (twoCopy (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case)) := by
  have hw00 : ω0.width = 0 := by rw [hw, hw0]
  have e0 := eq_emptyMarkH_of_width hl hw00
  have hw1 : (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).width = 0 := hw00
  have e1 := eq_emptyMarkH_of_width hU0 hw1
  have key := emptyRow_eq_of_ctx hb hw0 h2
  have n : ∀ X : Diagram, cellSchur (emptyRow (SkewGluing.normalize X)) = cellSchur (emptyRow X) :=
    fun X => cellSchur_emptyRow_translate _ X
  have e1' : MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case =
      emptyMarkH (SkewGluing.normalize L.U) := e1
  rw [e1']
  rw [e0, hE0]
  simp only [← emptyRow_eq_twoCopy]
  rw [n, n]
  exact key

theorem currentEq_of_branch_empty {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) (h2 : χ.D.card = 2) (hw0 : L.w = 0)
    (ω0 : MarkedInner) (hl : ω0.IsLegal) (hE0 : ω0.E = SkewGluing.normalize L.E)
    (hw : ω0.width = L.w)
    (hU0 : (MarkedInner.mk (SkewGluing.normalize L.U) ω0.W ω0.v ω0.case).IsLegal) :
    CurrentEq L :=
  currentEq_of_matched_branch hb hmf ω0 hl hE0 hw hU0 (twoCopy_eq_of_empty hb h2 hw0 ω0 hl hE0 hw hU0)

end SkewRibbonRecognition
