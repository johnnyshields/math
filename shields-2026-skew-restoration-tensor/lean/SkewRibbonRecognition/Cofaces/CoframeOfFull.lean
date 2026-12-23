-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CoframeOfFull.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CoframeOfFull.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CoframeOfFull.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CoframeFromAdjugate
import SkewCoframeRigidity.FixedCap.SpliceIdentity

/-!
# The coframes of a beta diagram from the adjugate of its full matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: for a beta diagram
`D` over a field with letters `h`, the right coframe vector `coframeVecOf h D` is the normalized
first column of `adj (fullMatrixOf h D)` and the left coframe vector `leftVecOf h D` is the
normalized last row, whenever the proper matrix is invertible.

* `coframeVecOf_eq_adjugate`, `leftVecOf_eq_adjugate`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap

variable {L : Type*} [Field L] {n : ℕ}

theorem properOf_fullMatrixOf (h : ℕ → L) (D : BetaDiagram (n + 1)) :
    properOf (fullMatrixOf h D) = properMatrixOf h D := rfl

/-- **The right coframe is the normalized first column of the adjugate.** -/
theorem coframeVecOf_eq_adjugate (h : ℕ → L) (D : BetaDiagram (n + 1))
    (hT : IsUnit (properMatrixOf h D).det) (j : Fin n) :
    coframeVecOf h D j = (fullMatrixOf h D).adjugate j.castSucc 0 /
      (fullMatrixOf h D).adjugate (Fin.last n) 0 := by
  rw [← properOf_fullMatrixOf] at hT
  have := neg_inv_mulVec_eq_adjugate (fullMatrixOf h D) hT j
  rw [← this]
  rfl

/-- **The left coframe is the normalized last row of the adjugate.** -/
theorem leftVecOf_eq_adjugate (h : ℕ → L) (D : BetaDiagram (n + 1))
    (hT : IsUnit (properMatrixOf h D).det) (i : Fin n) :
    leftVecOf h D i = (fullMatrixOf h D).adjugate (Fin.last n) i.succ /
      (fullMatrixOf h D).adjugate (Fin.last n) 0 := by
  rw [← properOf_fullMatrixOf] at hT
  have := neg_vecMul_inv_eq_adjugate (fullMatrixOf h D) hT i
  rw [← this]
  rfl

end SkewRibbonRecognition
