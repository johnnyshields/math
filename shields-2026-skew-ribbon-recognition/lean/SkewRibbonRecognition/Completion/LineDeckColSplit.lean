/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Complementary-column expansion of a source with removed slot columns

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` (mixed case):
"Complementary-column expansion thus gives the complete coarse Toeplitz determinant."

The square baseline `D` has index set `F ⊕ S`: the fixed columns `F` and the slot columns `S`.
The source `E` keeps the fixed columns and replaces the slot columns by the coarse columns `T`.
Then `D⁻¹ E = [[1, Y], [0, Σ]]` with `Y` the fixed rows and `Sg` the slot rows of `D⁻¹ T`.

* `colSplit D T`: the source `[D_F | T]`.
* `inv_mul_colSplit`: `D⁻¹ E = fromBlocks 1 Y 0 Σ`.
* `det_colSplit`: `det E = det D · det Σ`.
* `trace_inv_colSplit`: `tr (E⁻¹ E_Q) = tr (Sg⁻¹ X₂₂) + tr X₁₁ - tr (Y Sg⁻¹ X₂₁)` for `X = D⁻¹ E_Q`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {K : Type*} [CommRing K] {F S : Type*} [Fintype F] [Fintype S] [DecidableEq F]
  [DecidableEq S]

/-- The source `[D_F | T]` obtained from the baseline by replacing the slot columns. -/
def colSplit (D : Matrix (F ⊕ S) (F ⊕ S) K) (T : Matrix (F ⊕ S) S K) :
    Matrix (F ⊕ S) (F ⊕ S) K :=
  Matrix.of fun i j => Sum.elim (fun f => D i (Sum.inl f)) (fun c => T i c) j

variable (Dinv D : Matrix (F ⊕ S) (F ⊕ S) K) (T : Matrix (F ⊕ S) S K)

/-- **`D⁻¹ E` is block upper triangular.** -/
theorem inv_mul_colSplit (hD : Dinv * D = 1) :
    Dinv * colSplit D T =
      Matrix.fromBlocks 1 ((Dinv * T).submatrix Sum.inl id) 0 ((Dinv * T).submatrix Sum.inr id) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [colSplit, fromBlocks_apply₁₁, Matrix.mul_apply, of_apply, Sum.elim_inl, submatrix_apply,
      id]
    have := congrFun (congrFun hD (Sum.inl i)) (Sum.inl j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · simp only [colSplit, fromBlocks_apply₁₂, Matrix.mul_apply, of_apply, Sum.elim_inr, submatrix_apply,
      id]
  · simp only [colSplit, fromBlocks_apply₂₁, Matrix.mul_apply, of_apply, Sum.elim_inl, submatrix_apply,
      id, Matrix.zero_apply]
    have := congrFun (congrFun hD (Sum.inr i)) (Sum.inl j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · simp only [colSplit, fromBlocks_apply₂₂, Matrix.mul_apply, of_apply, Sum.elim_inr, submatrix_apply,
      id]

/-- **`det E = det D · det Σ`**, the complementary-column expansion. -/
theorem det_colSplit (hD : Dinv * D = 1) (hD' : D * Dinv = 1) :
    D.det * ((Dinv * T).submatrix Sum.inr id).det = (colSplit D T).det := by
  have h := inv_mul_colSplit Dinv D T hD
  have hdet : (Dinv * colSplit D T).det = ((Dinv * T).submatrix Sum.inr id).det := by
    rw [h, det_fromBlocks_zero₂₁, det_one, one_mul]
  have : D.det * (Dinv * colSplit D T).det = (colSplit D T).det := by
    rw [← det_mul, ← Matrix.mul_assoc, hD', Matrix.one_mul]
  rw [← hdet, this]

/-- **The sorting sign.**  Reading a matrix on `α` through two different bijections `e₁ e₂ : β ≃ α`
of the row and the column index sets changes its determinant by the sign of `e₁⁻¹ e₂`. -/
theorem det_submatrix_two_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (A : Matrix α α K) (e₁ e₂ : β ≃ α) :
    (A.submatrix e₁ e₂).det = (Equiv.Perm.sign (e₂.trans e₁.symm) : ℤ) • A.det := by
  have h : A.submatrix e₁ e₂ = (A.submatrix e₁ e₁).submatrix id (e₂.trans e₁.symm) := by
    ext i j; simp
  rw [h, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  simp

/-- **The trace of the normalized raised source.**  For the baseline `D` with inverse `D⁻¹`, the
source `E = [D_F | T]`, its raised version `E_Q = [D_{Q,F} | T_Q]`, and the invertible slot block
`Sg` of `D⁻¹ T`, with `X = D⁻¹ E_Q`:
`tr (E⁻¹ E_Q) = tr (Sg⁻¹ X_{SS}) + tr X_{FF} - tr (Y Sg⁻¹ X_{SF})`. -/
theorem trace_inv_colSplit (DQ : Matrix (F ⊕ S) (F ⊕ S) K) (TQ : Matrix (F ⊕ S) S K)
    (hD : D⁻¹ * D = 1) (hD' : D * D⁻¹ = 1)
    (hSg0 : IsUnit ((D⁻¹ * T).submatrix Sum.inr id).det) :
    Matrix.trace ((colSplit D T)⁻¹ * colSplit DQ TQ) =
      Matrix.trace (((D⁻¹ * T).submatrix Sum.inr id)⁻¹ *
          ((D⁻¹ * colSplit DQ TQ).submatrix Sum.inr Sum.inr))
        + Matrix.trace ((D⁻¹ * colSplit DQ TQ).submatrix Sum.inl Sum.inl)
        - Matrix.trace (((D⁻¹ * T).submatrix Sum.inl id) *
            ((D⁻¹ * T).submatrix Sum.inr id)⁻¹ *
            ((D⁻¹ * colSplit DQ TQ).submatrix Sum.inr Sum.inl)) := by
  set Y := (D⁻¹ * T).submatrix Sum.inl id
  set Sg := (D⁻¹ * T).submatrix Sum.inr id
  set X := D⁻¹ * colSplit DQ TQ
  have hZ := inv_mul_colSplit D⁻¹ D T hD
  have hE : colSplit D T = D * Matrix.fromBlocks (1 : Matrix F F K) Y 0 Sg := by
    rw [← hZ, ← Matrix.mul_assoc, hD', Matrix.one_mul]
  have hSg : IsUnit Sg := (isUnit_iff_isUnit_det _).mpr hSg0
  have hinv : (Matrix.fromBlocks (1 : Matrix F F K) Y 0 Sg)⁻¹ = Matrix.fromBlocks (1 : Matrix F F K) (-(Y * Sg⁻¹)) 0 Sg⁻¹ := by
    rw [inv_fromBlocks_zero₂₁_of_isUnit_iff _ _ _ (by simp [hSg])]
    simp
  rw [hE, Matrix.mul_inv_rev, hinv, Matrix.mul_assoc]
  change Matrix.trace (_ * X) = _
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, Matrix.fromBlocks_multiply]
  have ht : ∀ (A : Matrix F F K) (B : Matrix F S K) (C : Matrix S F K) (E : Matrix S S K),
      Matrix.trace (Matrix.fromBlocks A B C E) = Matrix.trace A + Matrix.trace E := by
    intro A B C E
    simp [Matrix.trace, Fintype.sum_sum_type]
  rw [ht]
  simp only [Matrix.one_mul, Matrix.zero_mul, zero_add, Matrix.trace_add, Matrix.neg_mul,
    Matrix.trace_neg, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.toBlocks₂₁]
  have e11 : (Matrix.of fun i j => X (Sum.inl i) (Sum.inl j)) = X.submatrix Sum.inl Sum.inl := rfl
  have e21 : (Matrix.of fun i j => X (Sum.inr i) (Sum.inl j)) = X.submatrix Sum.inr Sum.inl := rfl
  have e22 : (Matrix.of fun i j => X (Sum.inr i) (Sum.inr j)) = X.submatrix Sum.inr Sum.inr := rfl
  simp only [e11, e21, e22]
  abel

/-- Rows of a product through the split of the middle index. -/
theorem submatrix_inr_mul {α : Type*} [Fintype α] (A : Matrix (F ⊕ S) (F ⊕ S) K)
    (B : Matrix (F ⊕ S) α K) :
    (A * B).submatrix Sum.inr id =
      A.submatrix Sum.inr Sum.inl * B.submatrix Sum.inl id +
        A.submatrix Sum.inr Sum.inr * B.submatrix Sum.inr id := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

theorem submatrix_inl_mul {α : Type*} [Fintype α] (A : Matrix (F ⊕ S) (F ⊕ S) K)
    (B : Matrix (F ⊕ S) α K) :
    (A * B).submatrix Sum.inl id =
      A.submatrix Sum.inl Sum.inl * B.submatrix Sum.inl id +
        A.submatrix Sum.inl Sum.inr * B.submatrix Sum.inr id := by
  ext i j
  simp [Matrix.mul_apply, Fintype.sum_sum_type]

/-- **The trace of the normalized raised source as a compression plus a fixed trace.**
With `MC` the slot rows of the compression `D⁻¹ (T_Q - D_Q D⁻¹ T)`,
`tr (E⁻¹ E_Q) = tr (Σ⁻¹ MC) + tr (D⁻¹ D_Q)`. -/
theorem trace_colSplit_compress (DQ : Matrix (F ⊕ S) (F ⊕ S) K) (TQ : Matrix (F ⊕ S) S K)
    (hD : D⁻¹ * D = 1) (hD' : D * D⁻¹ = 1)
    (hSg0 : IsUnit ((D⁻¹ * T).submatrix Sum.inr id).det) :
    Matrix.trace ((colSplit D T)⁻¹ * colSplit DQ TQ) =
      Matrix.trace (((D⁻¹ * T).submatrix Sum.inr id)⁻¹ *
        (D⁻¹ * (TQ - DQ * D⁻¹ * T)).submatrix Sum.inr id) + Matrix.trace (D⁻¹ * DQ) := by
  rw [trace_inv_colSplit D T DQ TQ hD hD' hSg0]
  set N := D⁻¹ * DQ with hN
  set Y := (D⁻¹ * T).submatrix Sum.inl id
  set Sg := (D⁻¹ * T).submatrix Sum.inr id
  have hSg : IsUnit Sg := (isUnit_iff_isUnit_det _).mpr hSg0
  have hXSS : (D⁻¹ * colSplit DQ TQ).submatrix Sum.inr Sum.inr = (D⁻¹ * TQ).submatrix Sum.inr id := by
    ext i j; simp [Matrix.mul_apply, colSplit]
  have hXFF : (D⁻¹ * colSplit DQ TQ).submatrix Sum.inl Sum.inl = N.submatrix Sum.inl Sum.inl := by
    ext i j; simp [Matrix.mul_apply, colSplit, hN]
  have hXSF : (D⁻¹ * colSplit DQ TQ).submatrix Sum.inr Sum.inl = N.submatrix Sum.inr Sum.inl := by
    ext i j; simp [Matrix.mul_apply, colSplit, hN]
  have hMC : (D⁻¹ * (TQ - DQ * D⁻¹ * T)).submatrix Sum.inr id =
      (D⁻¹ * TQ).submatrix Sum.inr id - (N.submatrix Sum.inr Sum.inl * Y +
        N.submatrix Sum.inr Sum.inr * Sg) := by
    have e : D⁻¹ * (TQ - DQ * D⁻¹ * T) = D⁻¹ * TQ - N * (D⁻¹ * T) := by
      rw [Matrix.mul_sub, hN, Matrix.mul_assoc DQ, Matrix.mul_assoc]
    rw [e]
    ext i j
    have h := congrFun (congrFun (submatrix_inr_mul N (D⁻¹ * T)) i) j
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, id] at h ⊢
    rw [h]
  have htr : Matrix.trace N = Matrix.trace (N.submatrix Sum.inl Sum.inl) +
      Matrix.trace (N.submatrix Sum.inr Sum.inr) := by
    simp [Matrix.trace, Fintype.sum_sum_type]
  have hSS : Sg * Sg⁻¹ = 1 := Matrix.mul_nonsing_inv _ hSg0
  have h1 : Matrix.trace (Sg⁻¹ * (N.submatrix Sum.inr Sum.inl * Y)) =
      Matrix.trace (Y * Sg⁻¹ * N.submatrix Sum.inr Sum.inl) := by
    rw [Matrix.mul_assoc Y, Matrix.trace_mul_comm Y, ← Matrix.mul_assoc]
  have h2 : Matrix.trace (Sg⁻¹ * (N.submatrix Sum.inr Sum.inr * Sg)) =
      Matrix.trace (N.submatrix Sum.inr Sum.inr) := by
    rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hSS, Matrix.mul_one]
  rw [hXSS, hXFF, hXSF, hMC, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_add, Matrix.trace_add,
    htr, h1, h2]
  abel

end SkewRibbonRecognition.Comparison
