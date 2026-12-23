/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-!
# The inverse after a rank-one update, and after replacing one column

If `A P = P A = 1`, then `A + u wᵀ` has inverse `P − c⁻¹ (P u)(wᵀ P)` with `c = 1 + wᵀ P u`, whenever
`c ≠ 0`.  Replacing column `j` of `A` by `v` is the update with `u = v − A e_j` and `w = e_j`.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

theorem sherman_morrison_right (A P : Matrix n n K) (hAP : A * P = 1) (u w : n → K)
    (hc : 1 + w ⬝ᵥ (P *ᵥ u) ≠ 0) :
    (A + Matrix.vecMulVec u w) *
        (P - (1 + w ⬝ᵥ (P *ᵥ u))⁻¹ • Matrix.vecMulVec (P *ᵥ u) (w ᵥ* P)) = 1 := by
  have hAu : A *ᵥ (P *ᵥ u) = u := by rw [Matrix.mulVec_mulVec, hAP, Matrix.one_mulVec]
  set c := 1 + w ⬝ᵥ (P *ᵥ u) with hc'
  set X : Matrix n n K := Matrix.vecMulVec u (w ᵥ* P) with hX
  have e : (A + Matrix.vecMulVec u w) * (P - c⁻¹ • Matrix.vecMulVec (P *ᵥ u) (w ᵥ* P)) =
      A * P + Matrix.vecMulVec u w * P -
        (A * (c⁻¹ • Matrix.vecMulVec (P *ᵥ u) (w ᵥ* P)) +
          Matrix.vecMulVec u w * (c⁻¹ • Matrix.vecMulVec (P *ᵥ u) (w ᵥ* P))) := by
    simp only [Matrix.add_mul, Matrix.mul_sub]
  have t2 : Matrix.vecMulVec u w * P = X := Matrix.vecMulVec_mul u w P
  have t3 : A * (c⁻¹ • Matrix.vecMulVec (P *ᵥ u) (w ᵥ* P)) = c⁻¹ • X := by
    rw [Matrix.mul_smul, Matrix.mul_vecMulVec, hAu]
  have t4 : Matrix.vecMulVec u w * (c⁻¹ • Matrix.vecMulVec (P *ᵥ u) (w ᵥ* P)) =
      c⁻¹ • (w ⬝ᵥ (P *ᵥ u)) • X := by
    rw [Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec]
    simp only [hX, Matrix.vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    ext a b
    simp only [Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e, hAP, t2, t3, t4]
  have h1 : (1 : K) - c⁻¹ - c⁻¹ * (w ⬝ᵥ (P *ᵥ u)) = 0 := by
    have : c⁻¹ * c = 1 := inv_mul_cancel₀ hc
    have hd : w ⬝ᵥ (P *ᵥ u) = c - 1 := by rw [hc']; ring
    rw [hd]; field_simp; ring
  have h2 : X - (c⁻¹ • X + c⁻¹ • (w ⬝ᵥ (P *ᵥ u)) • X) = 0 := by
    have : X - (c⁻¹ • X + c⁻¹ • (w ⬝ᵥ (P *ᵥ u)) • X) =
        ((1 : K) - c⁻¹ - c⁻¹ * (w ⬝ᵥ (P *ᵥ u))) • X := by
      rw [sub_smul, sub_smul, one_smul, smul_smul]; abel
    rw [this, h1, zero_smul]
  calc (1 : Matrix n n K) + X - (c⁻¹ • X + c⁻¹ • (w ⬝ᵥ (P *ᵥ u)) • X)
      = 1 + (X - (c⁻¹ • X + c⁻¹ • (w ⬝ᵥ (P *ᵥ u)) • X)) := by abel
    _ = 1 := by rw [h2, add_zero]

end SkewRestorationBash
