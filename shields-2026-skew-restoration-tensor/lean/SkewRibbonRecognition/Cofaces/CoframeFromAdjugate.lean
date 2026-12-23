-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CoframeFromAdjugate.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CoframeFromAdjugate.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CoframeFromAdjugate.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.LinearCombination

/-!
# The coframes of a matrix from its adjugate

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: for the full matrix
`M` of a diagram (rows and columns indexed by `Fin (n+1)`, top row `0`, zero column `last`) with
proper matrix `T = M[1..n, 0..n-1]` and zero column `b₀ = M[1..n, n]`, the right coframe
`-T⁻¹ b₀` is the normalized first column of `adj M`, and the left coframe `-(M[0, 0..n-1]) T⁻¹` is
the normalized last row of `adj M`:

`-(T⁻¹ b₀)_j = adj M (j, 0) / adj M (n, 0)`,  `(-(row₀ T⁻¹))_i = adj M (n, i+1) / adj M (n, 0)`,

where `adj M (n, 0) = (-1)^n det T`.

* `adjugate_last_zero`, `neg_inv_mulVec_eq_adjugate`, `neg_vecMul_inv_eq_adjugate`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {L : Type*} [Field L] {n : ℕ}

/-- The proper matrix of a full matrix: the top row and the last column deleted. -/
def properOf (M : Matrix (Fin (n + 1)) (Fin (n + 1)) L) : Matrix (Fin n) (Fin n) L :=
  M.submatrix Fin.succ Fin.castSucc

/-- The corner entry of the adjugate is `(-1)^n det T`. -/
theorem adjugate_last_zero (M : Matrix (Fin (n + 1)) (Fin (n + 1)) L) :
    M.adjugate (Fin.last n) 0 = (-1) ^ n * (properOf M).det := by
  rw [adjugate_apply, det_succ_row_zero]
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp only [updateRow_self, Pi.single_eq_same, mul_one, Fin.succAbove_last]
    rfl
  · intro j _ hj
    simp [updateRow_self, Pi.single_apply, hj.symm]
  · simp

/-- **The right coframe from the first column of the adjugate.** -/
theorem neg_inv_mulVec_eq_adjugate (M : Matrix (Fin (n + 1)) (Fin (n + 1)) L)
    (hT : IsUnit (properOf M).det) (j : Fin n) :
    (-((properOf M)⁻¹ *ᵥ fun i => M i.succ (Fin.last n))) j =
      M.adjugate j.castSucc 0 / M.adjugate (Fin.last n) 0 := by
  have hw : M.adjugate (Fin.last n) 0 ≠ 0 := by
    rw [adjugate_last_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hT.ne_zero)
  set w : Fin n → L := fun j => M.adjugate j.castSucc 0 with hwdef
  have hrow : ∀ i : Fin n, (properOf M *ᵥ w) i + M.adjugate (Fin.last n) 0 * M i.succ (Fin.last n) = 0 := by
    intro i
    have h1 := congrFun (congrFun (mul_adjugate M) i.succ) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_ne (Fin.succ_ne_zero i), smul_zero, mul_apply] at h1
    rw [Fin.sum_univ_castSucc] at h1
    simp only [mulVec, dotProduct, properOf, submatrix_apply, hwdef]
    linear_combination h1
  have hsol : properOf M *ᵥ w = -(M.adjugate (Fin.last n) 0) • fun i => M i.succ (Fin.last n) := by
    funext i; have := hrow i; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination this
  have hw' : w = -(M.adjugate (Fin.last n) 0) • ((properOf M)⁻¹ *ᵥ fun i => M i.succ (Fin.last n)) := by
    have := congrArg (fun v => (properOf M)⁻¹ *ᵥ v) hsol
    simp only [mulVec_mulVec, nonsing_inv_mul _ hT, one_mulVec, mulVec_smul] at this
    exact this
  have := congrFun hw' j
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [eq_div_iff hw]
  simp only [hwdef] at this
  linear_combination (-1 : L) * this

/-- **The left coframe from the last row of the adjugate.** -/
theorem neg_vecMul_inv_eq_adjugate (M : Matrix (Fin (n + 1)) (Fin (n + 1)) L)
    (hT : IsUnit (properOf M).det) (i : Fin n) :
    (-((fun j : Fin n => M 0 j.castSucc) ᵥ* (properOf M)⁻¹)) i =
      M.adjugate (Fin.last n) i.succ / M.adjugate (Fin.last n) 0 := by
  have hw : M.adjugate (Fin.last n) 0 ≠ 0 := by
    rw [adjugate_last_zero]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hT.ne_zero)
  set u : Fin n → L := fun i => M.adjugate (Fin.last n) i.succ with hudef
  have hcol : ∀ j : Fin n, (u ᵥ* properOf M) j + M.adjugate (Fin.last n) 0 * M 0 j.castSucc = 0 := by
    intro j
    have h1 := congrFun (congrFun (adjugate_mul M) (Fin.last n)) j.castSucc
    simp only [Matrix.smul_apply, Matrix.one_apply_ne (Fin.castSucc_lt_last j).ne', smul_zero,
      mul_apply] at h1
    rw [Fin.sum_univ_succ] at h1
    simp only [vecMul, dotProduct, properOf, submatrix_apply, hudef]
    linear_combination h1
  have hsol : u ᵥ* properOf M = -(M.adjugate (Fin.last n) 0) • fun j : Fin n => M 0 j.castSucc := by
    funext j; have := hcol j; simp only [Pi.smul_apply, smul_eq_mul]; linear_combination this
  have hu' : u = -(M.adjugate (Fin.last n) 0) •
      ((fun j : Fin n => M 0 j.castSucc) ᵥ* (properOf M)⁻¹) := by
    have := congrArg (fun v => v ᵥ* (properOf M)⁻¹) hsol
    simp only [vecMul_vecMul, mul_nonsing_inv _ hT, vecMul_one, smul_vecMul] at this
    exact this
  have := congrFun hu' i
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
  rw [eq_div_iff hw]
  simp only [hudef] at this
  linear_combination (-1 : L) * this

end SkewRibbonRecognition
