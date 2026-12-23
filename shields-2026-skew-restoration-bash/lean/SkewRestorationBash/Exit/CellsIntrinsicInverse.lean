/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# The row-zero column and the last-column row of an inverse Jacobi--Trudi matrix

For an invertible `T` on `Fin (r + 1)` whose block `A = T(succ, castSucc)` is invertible, with
`a = T 0 last`, `v = T 0 (castSucc ·)`, `b = T (succ ·) last` and `χ = a - v · A⁻¹ b`:
the column `0` of `T⁻¹` is `(T⁻¹ last 0, T⁻¹ (castSucc j) 0) = (1, -A⁻¹ b) / χ`, and the row `last` of
`T⁻¹` is `(T⁻¹ last 0, T⁻¹ last (succ i)) = (1, -(v A⁻¹)) / χ`.  The inverse of a Jacobi--Trudi
matrix in this indexing has the coframe `(1, -A⁻¹ b)` and its reflection over the monic `χ` as its
terminal column and its initial row.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {r : ℕ}

/-- **The column `0` of the inverse.** -/
theorem inv_col_zero (T : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (hT : IsUnit T.det)
    (hA : IsUnit (T.submatrix Fin.succ Fin.castSucc).det) :
    let A := T.submatrix Fin.succ Fin.castSucc
    let b : Fin r → K := fun i => T i.succ (Fin.last r)
    let v : Fin r → K := fun j => T 0 j.castSucc
    let χ := T 0 (Fin.last r) - v ⬝ᵥ (A⁻¹ *ᵥ b)
    χ ≠ 0 ∧ T⁻¹ (Fin.last r) 0 = 1 / χ ∧
      ∀ j, T⁻¹ j.castSucc 0 = -(A⁻¹ *ᵥ b) j / χ := by
  intro A b v χ
  set z : Fin (r + 1) → K := fun j => T⁻¹ j 0 with hz
  have hTz : ∀ i, ∑ j, T i j * z j = if i = 0 then 1 else 0 := by
    intro i
    have h := congrFun (congrFun (Matrix.mul_nonsing_inv T hT) i) 0
    simpa [Matrix.mul_apply, Matrix.one_apply, hz] using h
  set zl := z (Fin.last r) with hzl
  set z' : Fin r → K := fun j => z j.castSucc with hz'
  have h0 : T 0 (Fin.last r) * zl + v ⬝ᵥ z' = 1 := by
    have := hTz 0
    rw [Fin.sum_univ_castSucc] at this
    simpa [dotProduct, mul_comm, add_comm, v, hz'] using this
  have h1 : ∀ i : Fin r, b i * zl + (A *ᵥ z') i = 0 := by
    intro i
    have := hTz i.succ
    rw [Fin.sum_univ_castSucc] at this
    simp only [Fin.succ_ne_zero, ite_false] at this
    simpa [Matrix.mulVec, dotProduct, mul_comm, add_comm, A, b, hz'] using this
  have h2 : A *ᵥ z' = -zl • b := by
    funext i
    have := h1 i
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination this
  have h3 : z' = -zl • (A⁻¹ *ᵥ b) := by
    have := congrArg (fun u => A⁻¹ *ᵥ u) h2
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec,
      Matrix.mulVec_smul] at this
    simpa using this
  have h4 : zl * χ = 1 := by
    rw [h3, dotProduct_smul] at h0
    simp only [smul_eq_mul, neg_mul] at h0
    simp only [χ]
    linear_combination h0
  have hχ : χ ≠ 0 := fun h => by rw [h, mul_zero] at h4; exact zero_ne_one h4
  refine ⟨hχ, ?_, fun j => ?_⟩
  · change zl = _
    field_simp
    linear_combination h4
  · change z' j = _
    rw [h3]
    simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    have : zl = 1 / χ := by field_simp; linear_combination h4
    rw [this]; field_simp

/-- **The row `last` of the inverse.** -/
theorem inv_row_last (T : Matrix (Fin (r + 1)) (Fin (r + 1)) K) (hT : IsUnit T.det)
    (hA : IsUnit (T.submatrix Fin.succ Fin.castSucc).det) :
    let A := T.submatrix Fin.succ Fin.castSucc
    let b : Fin r → K := fun i => T i.succ (Fin.last r)
    let v : Fin r → K := fun j => T 0 j.castSucc
    let χ := T 0 (Fin.last r) - v ⬝ᵥ (A⁻¹ *ᵥ b)
    χ ≠ 0 ∧ T⁻¹ (Fin.last r) 0 = 1 / χ ∧
      ∀ i, T⁻¹ (Fin.last r) i.succ = -(v ᵥ* A⁻¹) i / χ := by
  intro A b v χ
  set z : Fin (r + 1) → K := fun i => T⁻¹ (Fin.last r) i with hz
  have hzT : ∀ j, ∑ i, z i * T i j = if Fin.last r = j then 1 else 0 := by
    intro j
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul T hT) (Fin.last r)) j
    simpa [Matrix.mul_apply, Matrix.one_apply, hz] using h
  set z0 := z 0 with hz0
  set z' : Fin r → K := fun i => z i.succ with hz'
  have h0 : z0 * T 0 (Fin.last r) + z' ⬝ᵥ b = 1 := by
    have := hzT (Fin.last r)
    rw [Fin.sum_univ_succ] at this
    simpa [dotProduct, b, hz'] using this
  have h1 : ∀ j : Fin r, z0 * v j + (z' ᵥ* A) j = 0 := by
    intro j
    have := hzT j.castSucc
    rw [Fin.sum_univ_succ] at this
    have hne : Fin.last r ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
    simp only [hne, ite_false] at this
    simpa [Matrix.vecMul, dotProduct, v, A, hz'] using this
  have h2 : z' ᵥ* A = -z0 • v := by
    funext j
    have := h1 j
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination this
  have h3 : z' = -z0 • (v ᵥ* A⁻¹) := by
    have := congrArg (fun u => u ᵥ* A⁻¹) h2
    simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv A hA, Matrix.vecMul_one,
      Matrix.smul_vecMul] at this
    simpa using this
  have hb : (v ᵥ* A⁻¹) ⬝ᵥ b = v ⬝ᵥ (A⁻¹ *ᵥ b) := by rw [Matrix.dotProduct_mulVec]
  have h4 : z0 * χ = 1 := by
    rw [h3, smul_dotProduct, hb] at h0
    simp only [smul_eq_mul, neg_mul] at h0
    simp only [χ]
    linear_combination h0
  have hχ : χ ≠ 0 := fun h => by rw [h, mul_zero] at h4; exact zero_ne_one h4
  have hz0v : z0 = 1 / χ := by field_simp; linear_combination h4
  refine ⟨hχ, ?_, fun i => ?_⟩
  · exact hz0v
  · change z' i = _
    rw [h3]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hz0v]; field_simp

end SkewRestorationBash
