-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMaskClear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMaskClear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMaskClear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskBudget
import SkewRibbonRecognition.Completion.SourceReductionMaskChannels
import SkewRibbonRecognition.Completion.SourceReductionBridgeERecords

/-!
# Clearing the denominators of the restoration kernel

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): the full rows `ℓ_x` and columns `u_y` are the cleared vectors `ℓ̃_x`, `ũ_y` of
`SourceReductionMaskBudget` divided by `d = det N`, so the restoration kernel of the images in the
fraction field is the image of the cleared kernel divided by `d²` (`restoreKernel_map`).  Over `Λ`
the cleared kernel is a polynomial whose pivot weight is bounded by the kernel budget.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Matrix SkewGluing

section clear

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

local notation "ΛK" => FractionRing Lambda

theorem restoreKernel_map (Nl : Matrix n n Lambda) (Q0l : Matrix n m Lambda) (Pl : Matrix m n Lambda)
    (Kl : Matrix (n ⊕ m) (n ⊕ m) Lambda)
    (hd : algebraMap Lambda ΛK Nl.det ≠ 0) (x y : m) :
    restoreKernel (Nl.map (algebraMap Lambda ΛK)) (Q0l.map (algebraMap Lambda ΛK))
        (Pl.map (algebraMap Lambda ΛK)) (Kl.map (algebraMap Lambda ΛK)) x y =
      (algebraMap Lambda ΛK Nl.det)⁻¹ ^ 2 *
        algebraMap Lambda ΛK (kernelNum Nl Q0l Pl Nl.det Kl x y) := by
  set f := algebraMap Lambda ΛK with hf
  set d := Nl.det with hdd
  have hdet : (Nl.map f).det = f d := by
    rw [hdd]; exact (RingHom.map_det f Nl).symm
  have hinv : (Nl.map f)⁻¹ = (f d)⁻¹ • (Nl.adjugate).map f := by
    have h := RingHom.map_adjugate f Nl
    simp only [RingHom.mapMatrix_apply] at h
    rw [Matrix.inv_def, hdet, ← h, Ring.inverse_eq_inv']
  have hl : ∀ a, rowsV0 (Nl.map f) (Pl.map f) x a = (f d)⁻¹ * f (ellNum Nl Pl d x a) := by
    intro a
    rcases a with i | x'
    · simp only [rowsV0, fromCols_apply_inl, ellNum, Sum.elim_inl]
      rw [hinv]
      simp [Matrix.mul_apply, Matrix.smul_apply, Finset.mul_sum, map_sum, map_neg, map_mul]
    · simp only [rowsV0, fromCols_apply_inr, ellNum, Sum.elim_inr]
      by_cases h : x' = x
      · subst h; simp [Matrix.one_apply, hdd]; exact (inv_mul_cancel₀ hd).symm
      · simp [Matrix.one_apply, h, Ne.symm h]
  have hu : ∀ b, colsU0 (Nl.map f) (Q0l.map f) b y = (f d)⁻¹ * f (uNum Nl Q0l d y b) := by
    intro b
    rcases b with j | y'
    · simp only [colsU0, fromRows_apply_inl, uNum, Sum.elim_inl]
      rw [hinv]
      simp [Matrix.mul_apply, Matrix.smul_apply, Finset.mul_sum, map_sum, map_neg, map_mul]
    · simp only [colsU0, fromRows_apply_inr, uNum, Sum.elim_inr]
      by_cases h : y' = y
      · subst h; simp [Matrix.one_apply, hdd]; exact (inv_mul_cancel₀ hd).symm
      · simp [Matrix.one_apply, Ne.symm h, h]
  rw [restoreKernel_apply]
  unfold kernelNum
  simp only [dotProduct, Matrix.mulVec, map_sum, map_mul, hl, hu, Matrix.map_apply, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end clear

end SkewRibbonRecognition
