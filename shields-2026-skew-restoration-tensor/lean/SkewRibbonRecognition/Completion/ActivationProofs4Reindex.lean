-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Reindex.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Reindex.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Reindex.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The global scalar under a reindexing of rows and columns

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`):
the sorting signs of the rows and columns of a Jacobi-Trudi matrix are common ("the common actual
sorting signs") and cancel in `𝒢_Q`.  For `M = A.submatrix er ec` and `Kr = K.submatrix er ec`, with
two different equivalences `er`, `ec`,
`(adj M · Kr · adj M)_{i j} = (adj A · K · adj A)_{ec i, er j}` over every commutative ring
(`adjugate_mul_mul_adjugate_submatrix`); the determinants satisfy `(det M)² = (det A)²`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The permutation matrix `1.submatrix id σ` squares to a unit: `det² = 1`. -/
theorem det_permMat_sq (σ : m ≃ m) :
    ((1 : Matrix m m R).submatrix id σ).det ^ 2 = 1 := by
  have h : (1 : Matrix m m R).submatrix id σ = σ.symm.toPEquiv.toMatrix := by
    ext i j
    simp [PEquiv.toMatrix_apply, Matrix.one_apply, Equiv.toPEquiv, eq_comm, Equiv.eq_symm_apply]
  rw [h, det_permutation]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ.symm) with h1 | h1 <;> simp [h1]

theorem adjugate_mul_mul_adjugate_submatrix (A K : Matrix n n R) (er ec : m ≃ n) (i j : m) :
    (adjugate (A.submatrix er ec) * K.submatrix er ec * adjugate (A.submatrix er ec)) i j =
      (adjugate A * K * adjugate A) (ec i) (er j) := by
  set σ : m ≃ m := ec.trans er.symm with hσ
  set P : Matrix m m R := (1 : Matrix m m R).submatrix id σ with hP
  set Pi : Matrix m m R := (1 : Matrix m m R).submatrix id σ.symm with hPi
  have hPP : P * Pi = 1 := by
    ext a b
    rw [Matrix.mul_apply, Finset.sum_eq_single (σ.symm a)]
    · simp [hP, hPi, Matrix.one_apply, Equiv.eq_symm_apply]
    · intro z _ hz
      have : a ≠ σ z := fun h => hz (by rw [h]; simp)
      simp [hP, hPi, Matrix.one_apply, this]
    · simp
  have hPiP : Pi * P = 1 := by
    ext a b
    simp [hP, hPi, Matrix.mul_apply, Matrix.one_apply, Equiv.eq_symm_apply, eq_comm]
  have hdet : P.det ^ 2 = 1 := det_permMat_sq σ
  have hadjP : adjugate P = P.det • Pi := by
    calc adjugate P = Pi * (P * adjugate P) := by rw [← Matrix.mul_assoc, hPiP, one_mul]
      _ = _ := by rw [mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  set A' : Matrix m m R := A.submatrix er er with hA'
  set K' : Matrix m m R := K.submatrix er er with hK'
  have hM : A.submatrix er ec = A' * P := by
    ext x y
    simp [hA', hP, Matrix.mul_apply, Matrix.one_apply, hσ]
  have hK : K.submatrix er ec = K' * P := by
    ext x y
    simp [hK', hP, Matrix.mul_apply, Matrix.one_apply, hσ]
  have hadjA' : adjugate A' = (adjugate A).submatrix er er := adjugate_submatrix_equiv_self er A
  have hX : adjugate A' * K' * adjugate A' = (adjugate A * K * adjugate A).submatrix er er := by
    rw [hadjA', hK', Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rw [hM, hK, adjugate_mul_distrib]
  have key : adjugate P * adjugate A' * (K' * P) * (adjugate P * adjugate A') =
      Pi * (adjugate A' * K' * adjugate A') := by
    calc adjugate P * adjugate A' * (K' * P) * (adjugate P * adjugate A')
        = adjugate P * (adjugate A' * K') * (P * adjugate P) * adjugate A' := by
          simp only [Matrix.mul_assoc]
      _ = adjugate P * (adjugate A' * K') * (P.det • (1 : Matrix m m R)) * adjugate A' := by
          rw [mul_adjugate]
      _ = P.det • (adjugate P * (adjugate A' * K' * adjugate A')) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (P.det * P.det) • (Pi * (adjugate A' * K' * adjugate A')) := by
          rw [hadjP, Matrix.smul_mul, smul_smul]
      _ = _ := by rw [← sq, hdet, one_smul]
  rw [key, hX, Matrix.mul_apply, Finset.sum_eq_single (σ i)]
  · simp [hPi, Matrix.one_apply, hσ]
  · intro z _ hz
    have : i ≠ σ.symm z := fun h => hz (by rw [h]; simp)
    simp [hPi, Matrix.one_apply, this]
  · simp

/-- `(det A.submatrix er ec)² = (det A)²`. -/
theorem det_submatrix_sq (A : Matrix n n R) (er ec : m ≃ n) :
    (A.submatrix er ec).det ^ 2 = A.det ^ 2 := by
  set σ : m ≃ m := ec.trans er.symm with hσ
  have hM : A.submatrix er ec = (A.submatrix er er) * (1 : Matrix m m R).submatrix id σ := by
    ext x y
    simp [Matrix.mul_apply, Matrix.one_apply, hσ]
  rw [hM, det_mul, mul_pow, det_permMat_sq, mul_one, det_submatrix_equiv_self]

end SkewRibbonRecognition
