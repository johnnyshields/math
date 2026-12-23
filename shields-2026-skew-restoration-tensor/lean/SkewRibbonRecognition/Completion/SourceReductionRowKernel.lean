-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionRowKernel.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionRowKernel.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionRowKernel.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskClear

/-!
# A row of the restoration vectors against a cleared column

`shields-2026-skew-ribbon-recognition.tex`, proof of `rt:principal-star` ("All four channels and
the tail observation"): the full row `ℓ_x` is the cleared row `ℓ̃_x` over `d = det N`, so the
bilinear form of `ℓ_x`, the image of a kernel, and a column `c / d` is `d⁻²` times the image of the
cleared double sum (`row_kernel_col_map`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Matrix SkewGluing

section rowKernel

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

local notation "ΛK" => FractionRing Lambda

/-- The full row `ℓ_x` of the images is the image of the cleared row over `d`. -/
theorem rowsV0_map_entry (Nl : Matrix n n Lambda) (Pl : Matrix m n Lambda)
    (hd : algebraMap Lambda ΛK Nl.det ≠ 0) (x : m) (a : n ⊕ m) :
    rowsV0 (Nl.map (algebraMap Lambda ΛK)) (Pl.map (algebraMap Lambda ΛK)) x a =
      (algebraMap Lambda ΛK Nl.det)⁻¹ * algebraMap Lambda ΛK (ellNum Nl Pl Nl.det x a) := by
  set f := algebraMap Lambda ΛK with hf
  set d := Nl.det with hdd
  have hdet : (Nl.map f).det = f d := by
    rw [hdd]; exact (RingHom.map_det f Nl).symm
  have hinv : (Nl.map f)⁻¹ = (f d)⁻¹ • (Nl.adjugate).map f := by
    have h := RingHom.map_adjugate f Nl
    simp only [RingHom.mapMatrix_apply] at h
    rw [Matrix.inv_def, hdet, ← h, Ring.inverse_eq_inv']
  rcases a with i | x'
  · simp only [rowsV0, fromCols_apply_inl, ellNum, Sum.elim_inl]
    rw [hinv]
    simp [Matrix.mul_apply, Matrix.smul_apply, Finset.mul_sum, map_sum, map_neg, map_mul]
  · simp only [rowsV0, fromCols_apply_inr, ellNum, Sum.elim_inr]
    by_cases h : x' = x
    · subst h; simp [Matrix.one_apply, hdd]; exact (inv_mul_cancel₀ hd).symm
    · simp [Matrix.one_apply, h, Ne.symm h]

/-- **A row against a kernel and a cleared column.** -/
theorem row_kernel_col_map (Nl : Matrix n n Lambda) (Pl : Matrix m n Lambda)
    (Kl : Matrix (n ⊕ m) (n ⊕ m) Lambda) (cc : n ⊕ m → Lambda)
    (hd : algebraMap Lambda ΛK Nl.det ≠ 0) (x : m) :
    ∑ a, ∑ b, rowsV0 (Nl.map (algebraMap Lambda ΛK)) (Pl.map (algebraMap Lambda ΛK)) x a *
        Kl.map (algebraMap Lambda ΛK) a b *
        ((algebraMap Lambda ΛK Nl.det)⁻¹ * algebraMap Lambda ΛK (cc b)) =
      (algebraMap Lambda ΛK Nl.det)⁻¹ ^ 2 *
        algebraMap Lambda ΛK (∑ a, ∑ b, ellNum Nl Pl Nl.det x a * Kl a b * cc b) := by
  simp only [rowsV0_map_entry Nl Pl hd, map_sum, map_mul, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- The full column `u_y` of the images is the image of the cleared column over `d`. -/
theorem colsU0_map_entry (Nl : Matrix n n Lambda) (Q0l : Matrix n m Lambda)
    (hd : algebraMap Lambda ΛK Nl.det ≠ 0) (y : m) (b : n ⊕ m) :
    colsU0 (Nl.map (algebraMap Lambda ΛK)) (Q0l.map (algebraMap Lambda ΛK)) b y =
      (algebraMap Lambda ΛK Nl.det)⁻¹ * algebraMap Lambda ΛK (uNum Nl Q0l Nl.det y b) := by
  set f := algebraMap Lambda ΛK with hf
  set d := Nl.det with hdd
  have hdet : (Nl.map f).det = f d := by
    rw [hdd]; exact (RingHom.map_det f Nl).symm
  have hinv : (Nl.map f)⁻¹ = (f d)⁻¹ • (Nl.adjugate).map f := by
    have h := RingHom.map_adjugate f Nl
    simp only [RingHom.mapMatrix_apply] at h
    rw [Matrix.inv_def, hdet, ← h, Ring.inverse_eq_inv']
  rcases b with j | y'
  · simp only [colsU0, fromRows_apply_inl, uNum, Sum.elim_inl]
    rw [hinv]
    simp [Matrix.mul_apply, Matrix.smul_apply, Finset.mul_sum, map_sum, map_neg, map_mul]
  · simp only [colsU0, fromRows_apply_inr, uNum, Sum.elim_inr]
    by_cases h : y' = y
    · subst h; simp [Matrix.one_apply, hdd]; exact (inv_mul_cancel₀ hd).symm
    · simp [Matrix.one_apply, h, Ne.symm h]

/-- **A cleared row against a kernel and a column.** -/
theorem row_col_kernel_map (Nl : Matrix n n Lambda) (Q0l : Matrix n m Lambda)
    (Kl : Matrix (n ⊕ m) (n ⊕ m) Lambda) (rr : n ⊕ m → Lambda)
    (hd : algebraMap Lambda ΛK Nl.det ≠ 0) (y : m) :
    ∑ a, ∑ b, ((algebraMap Lambda ΛK Nl.det)⁻¹ * algebraMap Lambda ΛK (rr a)) *
        Kl.map (algebraMap Lambda ΛK) a b *
        colsU0 (Nl.map (algebraMap Lambda ΛK)) (Q0l.map (algebraMap Lambda ΛK)) b y =
      (algebraMap Lambda ΛK Nl.det)⁻¹ ^ 2 *
        algebraMap Lambda ΛK (∑ a, ∑ b, rr a * Kl a b * uNum Nl Q0l Nl.det y b) := by
  simp only [colsU0_map_entry Nl Q0l hd, map_sum, map_mul, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

end rowKernel

end SkewRibbonRecognition
