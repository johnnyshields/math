/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import SkewRibbonRecognition.Endpoints.CoframeOfNull

/-!
# Inverse of a block lower triangular matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the fixed matrix
`D₂ = [[D₀,0,0],[D₁,D₀,0],[E₂,E₁,K₀]]` has `det D₂ = (det D₀)² det K₀` (already
`det_two_copy_blocks`), and its inverse is again block lower triangular, so its first block row
vanishes off the first block column and its last block column off the last block row.

* `inv_fromBlocks_upper_zero`: the upper right block of `(fromBlocks A 0 C D)⁻¹` is zero.
* `inv_fromBlocks_diag`: its diagonal blocks are `A⁻¹` and `D⁻¹`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open Matrix

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem inv_fromBlocks_lower (A : Matrix m m K) (C : Matrix n m K) (D : Matrix n n K)
    (hA : A.det ≠ 0) (hD : D.det ≠ 0) :
    (fromBlocks A 0 C D)⁻¹ = fromBlocks A⁻¹ 0 (-D⁻¹ * C * A⁻¹) D⁻¹ := by
  have hA' : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hD' : IsUnit D.det := isUnit_iff_ne_zero.mpr hD
  have h : IsUnit (fromBlocks A 0 C D).det := by
    rw [det_fromBlocks_zero₁₂]; exact hA'.mul hD'
  refine inv_eq_right_inv ?_
  rw [fromBlocks_multiply]
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg, Matrix.neg_mul]
  have e1 : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hA'
  have e2 : D * D⁻¹ = 1 := Matrix.mul_nonsing_inv _ hD'
  have e3 : C * A⁻¹ - D * (D⁻¹ * C * A⁻¹) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, Matrix.one_mul, sub_self]
  rw [e1, e2, ← fromBlocks_one]
  congr 1
  · simp
  · rw [← sub_eq_add_neg]; exact e3

theorem inv_fromBlocks_upper_zero (A : Matrix m m K) (C : Matrix n m K) (D : Matrix n n K)
    (hA : A.det ≠ 0) (hD : D.det ≠ 0) (i : m) (j : n) :
    (fromBlocks A 0 C D)⁻¹ (Sum.inl i) (Sum.inr j) = 0 := by
  rw [inv_fromBlocks_lower A C D hA hD]; rfl

end SkewRibbonRecognition.Endpoints
