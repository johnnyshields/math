-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionBlockInv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionBlockInv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionBlockInv.lean (dependency closure of the cell admission)
import Mathlib

/-!
# The diagonal blocks of the inverse of a block triangular matrix

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The actual source blocks
and endpoint records"): the native matrix is block lower triangular in the marked and private
blocks, and the diagonal block of its inverse at any block is the inverse of the diagonal block
(`rt:principal-star` uses this at the first and the last block; the critical placements of the
mask budget need it at every block).  For a field, a finite index type, and a block index
`b : m → ℕ` with `M i j = 0` whenever `b i < b j`, the inverse is again block lower triangular
(`blockLower_inv`) and its block at `b = X` is the inverse of the block of `M` (`inv_blockEntry`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

section blockinv

variable {F : Type*} [Field F] {m : Type*} [Fintype m] [DecidableEq m]

/-- The inverse of a block lower triangular invertible matrix is block lower triangular. -/
theorem blockLower_inv (M : Matrix m m F) (b : m → ℕ) (hM : ∀ i j, b i < b j → M i j = 0)
    (hdet : IsUnit M.det) : ∀ i j, b i < b j → M⁻¹ i j = 0 := by
  have hT : BlockTriangular M.transpose b := fun i j hij => hM j i hij
  haveI : Invertible M := (Matrix.isUnit_iff_isUnit_det M).2 hdet |>.nonempty_invertible.some
  haveI : Invertible M.transpose := Matrix.invertibleTranspose M
  have h := Matrix.blockTriangular_inv_of_blockTriangular hT
  intro i j hij
  have e : M⁻¹ i j = (M.transpose)⁻¹ j i := by
    rw [← Matrix.transpose_nonsing_inv]; rfl
  rw [e]
  exact h hij

/-- The diagonal block of a matrix at the block `X` of the block index `b`. -/
def blockSub (M : Matrix m m F) (b : m → ℕ) (X : ℕ) : Matrix {i // b i = X} {i // b i = X} F :=
  M.submatrix Subtype.val Subtype.val

/-- **The diagonal block of the inverse is the inverse of the diagonal block.** -/
theorem inv_blockEntry (M : Matrix m m F) (b : m → ℕ) (hM : ∀ i j, b i < b j → M i j = 0)
    (hdet : IsUnit M.det) (X : ℕ) :
    blockSub M⁻¹ b X * blockSub M b X = 1 := by
  have hinv := blockLower_inv M b hM hdet
  have hMi : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  ext i j
  unfold blockSub
  have h := congrFun (congrFun hMi i.1) j.1
  rw [Matrix.mul_apply] at h
  rw [Matrix.mul_apply]
  have hsub : ∑ k, M⁻¹ i.1 k * M k j.1 = ∑ k : {k // b k = X}, M⁻¹ i.1 k.1 * M k.1 j.1 := by
    calc ∑ k, M⁻¹ i.1 k * M k j.1
        = ∑ k ∈ Finset.univ.filter (fun k => b k = X), M⁻¹ i.1 k * M k j.1 := by
          symm
          refine Finset.sum_filter_of_ne fun k _ hk => ?_
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hk (by rw [hM k j.1 (by rw [j.2]; exact hlt), mul_zero])
          · exact hk (by rw [hinv i.1 k (by rw [i.2]; exact hgt), zero_mul])
      _ = _ := Finset.sum_subtype _ (by simp) (fun k => M⁻¹ i.1 k * M k j.1)
  rw [hsub] at h
  simpa [Matrix.one_apply, Subtype.ext_iff] using h

end blockinv

end SkewRibbonRecognition
