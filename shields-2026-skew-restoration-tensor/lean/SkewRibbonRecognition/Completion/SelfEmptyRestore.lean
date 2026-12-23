-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyRestore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyRestore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyRestore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionMaskChannels

/-!
# The restoration kernel from two solutions of the native system

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer"
(`rt:self-empty-kernel`): the entry `(V₀ K U₀)(x, y)` of the restoration kernel is computed from
any solution `u` of `N u = Q₀(·, y)` and `ℓ` of `ℓ N = P(x, ·)`, with no inverse of `N`:

`ker(x, y) = K_{xy} - ℓ K_{·y} - K_{x·} u + ℓ K u`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {n m F : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] [Field F]

/-- **The restoration kernel entry from the two solutions.** -/
theorem restoreKernel_entry (N : Matrix n n F) (Q0 : Matrix n m F) (P : Matrix m n F)
    (K : Matrix (n ⊕ m) (n ⊕ m) F) (hN : IsUnit N.det) (x y : m) (u ℓ : n → F)
    (hu : N *ᵥ u = fun a => Q0 a y) (hℓ : ℓ ᵥ* N = fun b => P x b) :
    restoreKernel N Q0 P K x y =
      K (Sum.inr x) (Sum.inr y) - ∑ a, ℓ a * K (Sum.inl a) (Sum.inr y) -
        ∑ b, K (Sum.inr x) (Sum.inl b) * u b + ∑ a, ∑ b, ℓ a * K (Sum.inl a) (Sum.inl b) * u b := by
  have hu' : N⁻¹ *ᵥ (fun a => Q0 a y) = u := by
    rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN, Matrix.one_mulVec]
  have hℓ' : (fun b => P x b) ᵥ* N⁻¹ = ℓ := by
    rw [← hℓ, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hN, Matrix.vecMul_one]
  rw [restoreKernel_apply]
  have e1 : (rowsV0 N P x) = Sum.elim (fun a => -ℓ a) (fun b => if b = x then 1 else 0) := by
    funext c
    rcases c with a | b
    · simp [rowsV0, ← hℓ', Matrix.vecMul, dotProduct, Matrix.mul_apply]
    · simp [rowsV0, Matrix.one_apply, eq_comm]
  have e2 : (fun a => colsU0 N Q0 a y) = Sum.elim (fun a => -u a) (fun b => if b = y then 1 else 0) := by
    funext c
    rcases c with a | b
    · simp [colsU0, ← hu', Matrix.mulVec, dotProduct, Matrix.mul_apply]
    · simp [colsU0, Matrix.one_apply]
  rw [e1, e2]
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mul_sum,
    mul_neg, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.sum_const_zero, add_zero]
  have : ∀ a b, ℓ a * (K (Sum.inl a) (Sum.inl b) * u b) = ℓ a * K (Sum.inl a) (Sum.inl b) * u b :=
    fun a b => (mul_assoc _ _ _).symm
  have h3 : ∑ x₁, ∑ x₂, (if x₁ = x then K (Sum.inr x₁) (Sum.inl x₂) * u x₂ else 0) =
      ∑ b, K (Sum.inr x) (Sum.inl b) * u b := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp only [this, h3, sub_eq_add_neg]
  ring

end SkewRibbonRecognition
