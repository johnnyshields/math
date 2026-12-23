/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.CharZero.Infinite

/-!
# Formal reality of the fraction field of a polynomial ring over the rationals

Clear one common denominator of the squared fractions; evaluation over the rationals forces each
numerator to vanish.
-/

namespace SkewRestorationBash

open scoped nonZeroDivisors

private theorem finite_square_sum' {K : Type*} [Semiring K] {x : K} (hx : IsSumNonzeroSq x) :
    ∃ (n : ℕ) (f : Fin (n + 1) → K), f 0 ≠ 0 ∧ ∑ i, f i * f i = x := by
  induction hx with
  | @sq a ha =>
    exact ⟨0, fun _ => a, ha, by simp⟩
  | @sq_add a s ha hs ih =>
    obtain ⟨n, f, _, hf⟩ := ih
    refine ⟨n + 1, Fin.cons a f, ?_, ?_⟩
    · simpa using ha
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hf]

/-- The fraction field of a polynomial ring over the rationals is formally real. -/
theorem fractionField_mvPolynomial_isFormallyReal (σ : Type*) :
    IsFormallyReal (FractionRing (MvPolynomial σ ℚ)) where
  not_isSumNonzeroSq_zero := by
    intro hs
    obtain ⟨n, f, hf, hsum⟩ := finite_square_sum' hs
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite
      (MvPolynomial σ ℚ)⁰ f
    choose p hp using hb
    let a : MvPolynomial σ ℚ →+* FractionRing (MvPolynomial σ ℚ) :=
      algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))
    have hnum (i : Fin (n + 1)) : a (p i) = a (b : MvPolynomial σ ℚ) * f i := by
      simpa only [Algebra.smul_def] using hp i
    have hps : ∑ i, p i * p i = 0 := by
      apply IsFractionRing.injective (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))
      change a (∑ i, p i * p i) = a 0
      simp only [map_sum, map_mul, hnum, map_zero]
      calc
        _ = ∑ i, (a (b : MvPolynomial σ ℚ) * a (b : MvPolynomial σ ℚ)) * (f i * f i) :=
          Finset.sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _
        _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]
    have hp₀ : p 0 = 0 := by
      apply MvPolynomial.funext
      intro x
      have he := congrArg (MvPolynomial.eval x) hps
      simp only [map_sum, map_mul, map_zero] at he ⊢
      exact (Finset.sum_mul_self_eq_zero_iff Finset.univ _).mp he 0 (Finset.mem_univ _)
    have hb₀ : a (b : MvPolynomial σ ℚ) ≠ 0 := by
      exact fun h => nonZeroDivisors.coe_ne_zero b
        ((IsFractionRing.injective (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))
          (h.trans (map_zero a).symm))
    have hzero : a (b : MvPolynomial σ ℚ) * f 0 = 0 := by
      rw [← hnum, hp₀, map_zero]
    exact hf ((mul_eq_zero.mp hzero).resolve_left hb₀)

end SkewRestorationBash
