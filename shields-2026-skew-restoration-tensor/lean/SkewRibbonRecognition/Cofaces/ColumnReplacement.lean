-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ColumnReplacement.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ColumnReplacement.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ColumnReplacement.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The one-column replacement identity

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: the matrix `M_Z` of
`Z` is the square baseline `B_s` with its last returned column `α = 2r + s` replaced by the column
`b_t`.  With `r₀ = B⁻¹ b`, `f = r₀_α`, `ℓ = e_αᵀ B⁻¹`, and `u = r₀ - e_α`,

`adj M = det B · (f B⁻¹ - u ℓ)`,

which is `det B (g ℓ + f K)` with `g = e_α - r₀ + f e_α` and `K = (I - e_α e_αᵀ) B⁻¹`.

* `updateCol_eq_mul`: `M = B E` for the identity with its column `α` replaced by `r₀`.
* `adjugate_updateCol`: the identity, when `f ≠ 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- Replacing a column of `B` is multiplying by the identity with that column replaced by
`B⁻¹ b`. -/
theorem updateCol_eq_mul (B : Matrix n n K) (hB : IsUnit B.det) (α : n) (b : n → K) :
    B.updateCol α b = B * (1 : Matrix n n K).updateCol α (B⁻¹ *ᵥ b) := by
  ext i j
  by_cases hj : j = α
  · subst hj
    simp only [updateCol_self, mul_apply]
    have : B *ᵥ (B⁻¹ *ᵥ b) = b := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hB, one_mulVec]
    exact (congrFun this i).symm
  · simp [mul_apply, updateCol_apply, hj, one_apply, Matrix.updateCol_ne hj]

/-- The determinant of the identity with a column replaced. -/
theorem det_one_updateCol (α : n) (v : n → K) : ((1 : Matrix n n K).updateCol α v).det = v α := by
  have := cramer_apply (1 : Matrix n n K) v α
  rw [← this, cramer_eq_adjugate_mulVec, adjugate_one, one_mulVec]

/-- **The adjugate of a column replacement.** -/
theorem adjugate_updateCol (B : Matrix n n K) (hB : IsUnit B.det) (α : n) (b : n → K)
    (hf : (B⁻¹ *ᵥ b) α ≠ 0) :
    (B.updateCol α b).adjugate =
      B.det • ((B⁻¹ *ᵥ b) α • B⁻¹ -
        vecMulVec (B⁻¹ *ᵥ b - Pi.single α 1) (Pi.single α 1 ᵥ* B⁻¹)) := by
  set r₀ := B⁻¹ *ᵥ b with hr₀
  set f := r₀ α with hf0
  set E : Matrix n n K := (1 : Matrix n n K).updateCol α r₀ with hE
  set X : Matrix n n K := f • (1 : Matrix n n K) - vecMulVec (r₀ - Pi.single α 1) (Pi.single α 1) with hX
  have hdetE : E.det = f := det_one_updateCol α r₀
  have hE' : E = 1 + vecMulVec (r₀ - Pi.single α 1) (Pi.single α 1) := by
    ext i j
    by_cases hj : j = α
    · subst hj; simp [hE, vecMulVec_apply, one_apply]; split_ifs <;> simp_all
    · simp [hE, vecMulVec_apply, one_apply, Matrix.updateCol_ne hj, Pi.single_apply, hj]
  have hq : (Pi.single α (1 : K) : n → K) ⬝ᵥ (r₀ - Pi.single α 1) = f - 1 := by
    simp [Pi.single_apply, dotProduct, hf0]
  have hEX : E * X = f • (1 : Matrix n n K) := by
    rw [hE', hX, add_mul, one_mul, mul_sub, Matrix.mul_smul, mul_one, Matrix.vecMulVec_mul_vecMulVec, hq,
      vecMulVec_smul]
    module
  have hadj : E.adjugate = X := by
    have h1 : E.adjugate * (E * X) = f • E.adjugate := by rw [hEX, Matrix.mul_smul, mul_one]
    have h2 : E.adjugate * (E * X) = f • X := by
      rw [← Matrix.mul_assoc, adjugate_mul, hdetE, Matrix.smul_mul, Matrix.one_mul]
    exact smul_right_injective _ hf (h1.symm.trans h2)
  have hadjB : B.adjugate = B.det • B⁻¹ := by
    have := adjugate_mul B
    calc B.adjugate = B.adjugate * (B * B⁻¹) := by rw [mul_nonsing_inv _ hB, mul_one]
      _ = B.det • B⁻¹ := by rw [← Matrix.mul_assoc, this, Matrix.smul_mul, Matrix.one_mul]
  rw [updateCol_eq_mul B hB α b, adjugate_mul_distrib, hadj, hadjB, Matrix.mul_smul, hX, Matrix.sub_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.vecMulVec_mul]

end SkewRibbonRecognition
