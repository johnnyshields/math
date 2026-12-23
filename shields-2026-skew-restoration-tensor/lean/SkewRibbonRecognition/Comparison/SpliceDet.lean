-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SpliceDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SpliceDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SpliceDet.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The rectangular splice determinant

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Whole currents and the first
complete grade" (`app:physical`, `ph:rectangular-splice`), the determinant identity
`s_F = ∑ ℓ_x R_y h_{Q+x-y}`.

For `A` and `K` square of size `m + 1`, the matrix of the two-copy composition is the block
matrix `[[A, K], [0, A]]` with the row `p = 0` of the lower block and the column `q = last` of
the left block removed.  Its determinant is the entry `(adj A * K * adj A)_{q, p}`, which is
`∑ ℓ_x K_{xy} R_y` with `ℓ_x = cof_{x,0} A` and `R_y = cof_{S,y} A`.  The proof computes the
adjugate of the block matrix over a domain with `det A ≠ 0` and reads one cofactor.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {R : Type*} [CommRing R] {m : ℕ}

/-- The block matrix `[[A, K], [0, A]]` on `Fin (m + 1) ⊕ Fin (m + 1)`, reindexed by position to
`Fin ((m + 1) + (m + 1))`. -/
def spliceBig (A K : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    Matrix (Fin ((m + 1) + (m + 1))) (Fin ((m + 1) + (m + 1))) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A K 0 A)

/-- The square matrix of the splice: `spliceBig A K` without its row `m + 1` (the row `p = 0` of the
lower block) and without its column `m` (the column `q = last` of the left block). -/
def spliceMatrix (A K : Matrix (Fin (m + 1)) (Fin (m + 1)) R) :
    Matrix (Fin (m + 1 + m)) (Fin (m + 1 + m)) R :=
  (spliceBig A K).submatrix (Fin.succAbove (⟨m + 1, by omega⟩ : Fin ((m + 1) + (m + 1))))
    (Fin.succAbove (⟨m, by omega⟩ : Fin ((m + 1) + (m + 1))))

/-- The adjugate of `[[A, K], [0, A]]` over a domain, for `det A ≠ 0`. -/
theorem adjugate_fromBlocks_splice [IsDomain R] (A K : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hA : A.det ≠ 0) :
    adjugate (fromBlocks A K 0 A)
      = fromBlocks (A.det • adjugate A) (-(adjugate A * K * adjugate A)) 0
          (A.det • adjugate A) := by
  set Big := fromBlocks A K 0 A with hBig
  set C : Matrix (Fin (m + 1) ⊕ Fin (m + 1)) (Fin (m + 1) ⊕ Fin (m + 1)) R :=
    fromBlocks (A.det • adjugate A) (-(adjugate A * K * adjugate A)) 0 (A.det • adjugate A) with hC
  have hdet : Big.det = A.det * A.det := by
    rw [hBig, det_fromBlocks_zero₂₁]
  have h1 : Big * C = (A.det * A.det) • (1 : Matrix _ _ R) := by
    rw [hBig, hC, fromBlocks_multiply]
    have a1 : A * (A.det • adjugate A) = (A.det * A.det) • (1 : Matrix _ _ R) := by
      rw [Matrix.mul_smul, mul_adjugate, smul_smul]
    have a2 : A * -(adjugate A * K * adjugate A) + K * (A.det • adjugate A) = 0 := by
      rw [Matrix.mul_neg, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_adjugate]
      simp
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
    rw [a2, a1]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.one_apply, fromBlocks]
  have h2 : adjugate Big * Big = (A.det * A.det) • (1 : Matrix _ _ R) := by
    rw [adjugate_mul, hdet]
  have hne : A.det * A.det ≠ 0 := mul_ne_zero hA hA
  have h3 : (A.det * A.det) • adjugate Big = (A.det * A.det) • C := by
    calc (A.det * A.det) • adjugate Big = adjugate Big * ((A.det * A.det) • 1) := by
          rw [Matrix.mul_smul, Matrix.mul_one]
      _ = adjugate Big * (Big * C) := by rw [h1]
      _ = (adjugate Big * Big) * C := by rw [Matrix.mul_assoc]
      _ = (A.det * A.det) • C := by rw [h2, smul_mul_assoc, Matrix.one_mul]
  ext i j
  have := congrFun (congrFun h3 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hne this

/-- `ph:rectangular-splice`, determinant form: the splice matrix has determinant
`(adj A * K * adj A)_{q, p}` with `q` the last column and `p = 0` the first row. -/
theorem det_spliceMatrix [IsDomain R] (A K : Matrix (Fin (m + 1)) (Fin (m + 1)) R)
    (hA : A.det ≠ 0) :
    (spliceMatrix A K).det = (adjugate A * K * adjugate A) (Fin.last m) 0 := by
  have h := adjugate_fin_succ_eq_det_submatrix (spliceBig A K)
    (⟨m, by omega⟩ : Fin ((m + 1) + (m + 1))) (⟨m + 1, by omega⟩ : Fin ((m + 1) + (m + 1)))
  have hadj : adjugate (spliceBig A K) = reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (A.det • adjugate A) (-(adjugate A * K * adjugate A)) 0
        (A.det • adjugate A)) := by
    unfold spliceBig
    rw [adjugate_reindex, adjugate_fromBlocks_splice A K hA]
  have e1 : finSumFinEquiv.symm (⟨m, by omega⟩ : Fin ((m + 1) + (m + 1)))
      = Sum.inl (Fin.last m) := by
    have : (⟨m, by omega⟩ : Fin ((m + 1) + (m + 1))) = Fin.castAdd (m + 1) (Fin.last m) :=
      Fin.ext rfl
    rw [this, finSumFinEquiv_symm_apply_castAdd]
  have e2 : finSumFinEquiv.symm (⟨m + 1, by omega⟩ : Fin ((m + 1) + (m + 1)))
      = Sum.inr (0 : Fin (m + 1)) := by
    have : (⟨m + 1, by omega⟩ : Fin ((m + 1) + (m + 1))) = Fin.natAdd (m + 1) (0 : Fin (m + 1)) :=
      Fin.ext rfl
    rw [this, finSumFinEquiv_symm_apply_natAdd]
  rw [hadj] at h
  simp only [reindex_apply, submatrix_apply, e1, e2, fromBlocks_apply₁₂, Matrix.neg_apply] at h
  have hsign : ((-1 : R) ^ (m + 1 + m)) = -1 := by
    rw [show m + 1 + m = 2 * m + 1 by ring, pow_succ, pow_mul]; simp
  rw [hsign] at h
  unfold spliceMatrix
  linear_combination h

end SkewRibbonRecognition.Comparison
