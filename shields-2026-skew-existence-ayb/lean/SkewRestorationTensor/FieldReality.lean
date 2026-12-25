/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/FieldReality.lean (cited tensor)
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Localization.Integer
import SkewRestorationClock.Operators.Diagram

/-!
# Formal reality of the complete-letter field

Clear a common denominator of the squares and evaluate at rational points. Each numerator is
then zero, so the finite traces in `lem:path` need no extra positivity assumption on the actual
coefficient field.
-/

namespace SkewRestorationTensor

open scoped nonZeroDivisors

private theorem finite_nonzero_square_sum {K : Type*} [Semiring K] {x : K}
    (hx : IsSumNonzeroSq x) : ∃ n : ℕ, ∃ f : Fin (n + 1) → K,
      f 0 ≠ 0 ∧ ∑ i, f i * f i = x := by
  induction hx with
  | @sq a ha => exact ⟨0, fun _ => a, ha, by simp⟩
  | @sq_add a s ha hs ih =>
    obtain ⟨n, f, _, hf⟩ := ih
    refine ⟨n + 1, Fin.cons a f, ?_, ?_⟩
    · simpa using ha
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hf]

section RationalPolynomial

variable (σ : Type*)
local notation "R" => MvPolynomial σ ℚ
local notation "F" => FractionRing R

/-- A rational function field on any set of indeterminates is formally real. -/
theorem rational_function_field_formally_real : IsFormallyReal F where
  not_isSumNonzeroSq_zero := by
    classical
    intro h
    obtain ⟨n, f, hf, hsum⟩ := finite_nonzero_square_sum h
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite R⁰ f
    choose num hnum using hb
    let a : R →+* F := algebraMap R F
    have hmul (i : Fin (n + 1)) : a (num i) = a (b : R) * f i := by
      simpa only [Algebra.smul_def] using hnum i
    have hzero : ∑ i, num i * num i = 0 := by
      apply IsFractionRing.injective R F
      change a (∑ i, num i * num i) = a 0
      simp only [map_sum, map_mul, map_zero, hmul]
      calc
        _ = ∑ i, (a (b : R) * a (b : R)) * (f i * f i) :=
          Finset.sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _
        _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]
    have hn : num 0 = 0 := by
      apply MvPolynomial.funext
      intro x
      have hx := congrArg (MvPolynomial.eval x) hzero
      simp only [map_sum, map_mul, map_zero] at hx ⊢
      exact (Finset.sum_mul_self_eq_zero_iff Finset.univ _).mp hx _ (Finset.mem_univ _)
    have hb0 : a (b : R) ≠ 0 := by
      exact fun h' => nonZeroDivisors.coe_ne_zero b
        (IsFractionRing.injective R F (h'.trans (map_zero a).symm))
    have H : a (b : R) * f 0 = 0 := by rw [← hmul, hn, map_zero]
    exact hf ((mul_eq_zero.mp H).resolve_left hb0)

end RationalPolynomial

/-- The fraction field of the positive complete letters in `subsec:proper` is formally real. -/
theorem complete_letter_field_formally_real :
    IsFormallyReal SkewRestorationClock.Operators.LambdaField :=
  rational_function_field_formally_real ℕ+

end SkewRestorationTensor
