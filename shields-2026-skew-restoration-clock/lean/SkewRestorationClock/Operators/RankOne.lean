/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.CharP.Defs

/-!
# Rank-one tensors

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "For one occurrence the extreme row and column determine both
factors.  For two, they give columns `e ± d` and rows `e_w^t ± l`; the whole tensor identity gives
`d l = 0`.  Thus one factor is common to the two occurrences."

* `vecMulVec_eq_iff`: two nonzero rank-one tensors that agree have proportional factors with
  reciprocal constants.
* `eq_zero_or_eq_zero_of_two_occurrences`: if `(e + d) ⊗ (r + l) + (e - d) ⊗ (r - l) = 2 e ⊗ r`
  then `d = 0` or `l = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix

variable {K : Type*} [Field K] {n : Type*} [Fintype n]

/-- Equal nonzero rank-one tensors have proportional factors. -/
theorem vecMulVec_eq_iff {x y x' y' : n → K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : vecMulVec x y = vecMulVec x' y') :
    ∃ c : K, c ≠ 0 ∧ x' = c • x ∧ y = c • y' := by
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon; exact hx (funext fun i => by_contra fun hi => hcon ⟨i, hi⟩)
  obtain ⟨j0, hj0⟩ : ∃ j, y j ≠ 0 := by
    by_contra hcon; exact hy (funext fun i => by_contra fun hi => hcon ⟨i, hi⟩)
  have e : ∀ i j, x i * y j = x' i * y' j := fun i j => by
    have := congrFun (congrFun h i) j
    simpa [vecMulVec_apply] using this
  have h00 := e i0 j0
  have hx0 : x' i0 ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h00; exact mul_ne_zero hi0 hj0 h00
  have hy0 : y' j0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at h00; exact mul_ne_zero hi0 hj0 h00
  refine ⟨x' i0 / x i0, div_ne_zero hx0 hi0, ?_, ?_⟩
  · have hyc : y j0 = (x' i0 / x i0) * y' j0 := by
      field_simp; linear_combination h00
    funext i
    have := e i j0
    rw [hyc] at this
    simp only [Pi.smul_apply, smul_eq_mul]
    apply mul_right_cancel₀ hy0
    linear_combination -this
  · funext j
    simp only [Pi.smul_apply, smul_eq_mul]
    have := e i0 j
    field_simp
    linear_combination this

/-- Two occurrences: if `(e + d) ⊗ (r + l) + (e - d) ⊗ (r - l) = 2 e ⊗ r`, then `d ⊗ l = 0`, so
`d = 0` or `l = 0` (`(char K ≠ 2)`). -/
theorem eq_zero_or_eq_zero_of_two_occurrences [CharZero K] {e d r l : n → K}
    (h : vecMulVec (e + d) (r + l) + vecMulVec (e - d) (r - l) = (2 : K) • vecMulVec e r) :
    d = 0 ∨ l = 0 := by
  have h1 : (2 : K) • vecMulVec d l = 0 := by
    have : vecMulVec (e + d) (r + l) + vecMulVec (e - d) (r - l) =
        (2 : K) • vecMulVec e r + (2 : K) • vecMulVec d l := by
      ext i j; simp [vecMulVec_apply]; ring
    rw [this] at h
    exact add_eq_left.mp h
  have h2 : vecMulVec d l = 0 := by
    rcases smul_eq_zero.mp h1 with h0 | h0
    · exact absurd h0 two_ne_zero
    · exact h0
  exact vecMulVec_eq_zero.mp h2

end SkewRestorationClock.Operators
