/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The adjugate under a reordering of the columns or rows

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "First responses and the unshifted
defect" (`app:physical`, `ph:first-grade`): the sorting sign `τ_I`.

Permuting the columns of a matrix by `σ` multiplies its determinant by `sign σ`, and the adjugate
entry `(i, j)` of the permuted matrix is `sign σ` times the entry `(σ i, j)` of the original.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open Matrix Equiv

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem det_submatrix_perm_cols (A : Matrix ι ι R) (σ : Perm ι) :
    (A.submatrix id σ).det = (Perm.sign σ : ℤ) • A.det := by
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
  simp [Units.smul_def, zsmul_eq_mul]

theorem adjugate_submatrix_perm_cols (A : Matrix ι ι R) (σ : Perm ι) (i j : ι) :
    adjugate (A.submatrix id σ) i j = (Perm.sign σ : ℤ) • adjugate A (σ i) j := by
  rw [adjugate_apply, adjugate_apply]
  have e : (A.submatrix id σ).updateRow j (Pi.single i 1) =
      (A.updateRow j (Pi.single (σ i) 1)).submatrix id σ := by
    ext r c
    simp only [Matrix.updateRow_apply, Matrix.submatrix_apply, id]
    by_cases hr : r = j
    · subst hr; simp [Pi.single_apply, σ.injective.eq_iff]
    · simp [hr]
  rw [e, det_submatrix_perm_cols]

theorem adjugate_submatrix_perm_rows (A : Matrix ι ι R) (σ : Perm ι) (i j : ι) :
    adjugate (A.submatrix σ id) i j = (Perm.sign σ : ℤ) • adjugate A i (σ j) := by
  have e : A.submatrix σ id = (Aᵀ.submatrix id σ)ᵀ := by ext; rfl
  rw [e, ← Matrix.adjugate_transpose, Matrix.transpose_apply,
    adjugate_submatrix_perm_cols, ← Matrix.adjugate_transpose]
  rfl

end SkewRibbonRecognition.Endpoints
