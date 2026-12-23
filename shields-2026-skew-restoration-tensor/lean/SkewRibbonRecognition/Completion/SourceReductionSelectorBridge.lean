-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionSelectorBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionSelectorBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionSelectorBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionSelectors
import SkewRibbonRecognition.Completion.SourceReductionEndSeeds
import SkewRibbonRecognition.Completion.BorderedAdjugate

/-!
# The native record parts as cleared selectors

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and the
tail observation"): over the fraction ring, `det N · (e_p E_N)` is the image of the cleared selector
row `selectorRow N p`, and `det N · (E_N e_q)` the image of the cleared selector column
`selectorCol N q`, where `E_N = diag (N⁻¹, 0)` and `N` is the image of a matrix over `Λ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing SkewRibbonRecognition.Comparison

section selectorBridge

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {K : Type*} [Field K] [Algebra Lambda K]

/-- `det N · (e_p E_N)` is the image of the cleared selector row. -/
theorem det_smul_rowSel_borderE (N' : Matrix ι ι Lambda)
    (hdet : (N'.map (algebraMap Lambda K)).det ≠ 0) (p : ι) (a : ι ⊕ κ) :
    (((N'.map (algebraMap Lambda K)).det) •
        (rowSel (R := K) (n := κ) (Sum.inl p) *
          borderE (N'.map (algebraMap Lambda K)) κ)) () a =
      algebraMap Lambda K (selectorRow N' p a) := by
  have hadjm : (N'.map (algebraMap Lambda K)).adjugate = (N'.adjugate).map (algebraMap Lambda K) :=
    ((algebraMap Lambda K).map_adjugate N').symm
  have hinv : (N'.map (algebraMap Lambda K)).det • (N'.map (algebraMap Lambda K))⁻¹ =
      (N'.map (algebraMap Lambda K)).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet, one_smul]
  have hentry : ∀ i, (N'.map (algebraMap Lambda K)).det *
      (N'.map (algebraMap Lambda K))⁻¹ p i = algebraMap Lambda K (N'.adjugate p i) := by
    intro i
    have := congrFun (congrFun hinv p) i
    rw [hadjm] at this
    simpa using this
  rcases a with i | x
  · simp [rowSel, borderE, selectorRow, Matrix.mul_apply, Matrix.fromBlocks, hentry]
  · simp [rowSel, borderE, selectorRow, Matrix.mul_apply, Matrix.fromBlocks]

/-- `det N · (E_N e_q)` is the image of the cleared selector column. -/
theorem det_smul_borderE_colSel (N' : Matrix ι ι Lambda)
    (hdet : (N'.map (algebraMap Lambda K)).det ≠ 0) (q : ι) (b : ι ⊕ κ) :
    (((N'.map (algebraMap Lambda K)).det) •
        (borderE (N'.map (algebraMap Lambda K)) κ *
          colSel (R := K) (n := κ) (Sum.inl q))) b () =
      algebraMap Lambda K (selectorCol N' q b) := by
  have hadjm : (N'.map (algebraMap Lambda K)).adjugate = (N'.adjugate).map (algebraMap Lambda K) :=
    ((algebraMap Lambda K).map_adjugate N').symm
  have hinv : (N'.map (algebraMap Lambda K)).det • (N'.map (algebraMap Lambda K))⁻¹ =
      (N'.map (algebraMap Lambda K)).adjugate := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', smul_smul, mul_inv_cancel₀ hdet, one_smul]
  have hentry : ∀ j, (N'.map (algebraMap Lambda K)).det *
      (N'.map (algebraMap Lambda K))⁻¹ j q = algebraMap Lambda K (N'.adjugate j q) := by
    intro j
    have := congrFun (congrFun hinv j) q
    rw [hadjm] at this
    simpa using this
  rcases b with j | y
  · simp [colSel, borderE, selectorCol, Matrix.mul_apply, Matrix.fromBlocks, hentry]
  · simp [colSel, borderE, selectorCol, Matrix.mul_apply, Matrix.fromBlocks]

end selectorBridge

end SkewRibbonRecognition
