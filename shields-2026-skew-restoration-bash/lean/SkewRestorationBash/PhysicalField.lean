/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Localization.Integer
import SkewCoframeRigidity.Coframe.Defs

/-!
# Formal reality of the physical coefficient field

For `a24cap:positive-RB`, clear one common denominator of the squared fractions.
Evaluation over the rationals forces each numerator to be zero. This also works
in the companion's coherent field, which has the additional letter at zero.
-/

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField CohRing)
open scoped nonZeroDivisors

private theorem finite_square_sum {K : Type*} [Semiring K] {x : K}
    (hx : IsSumNonzeroSq x) :
    ∃ (n : ℕ) (f : Fin (n + 1) → K), f 0 ≠ 0 ∧ ∑ i, f i * f i = x := by
  induction hx with
  | @sq a ha =>
    exact ⟨0, fun _ => a, ha, by simp⟩
  | @sq_add a s ha hs ih =>
    obtain ⟨n, f, _, hf⟩ := ih
    refine ⟨n + 1, Fin.cons a f, ?_, ?_⟩
    · simpa using ha
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hf]

/-- The actual raw field used by the coframes is formally real. -/
theorem coh_field_isFormallyReal : IsFormallyReal CohField where
  not_isSumNonzeroSq_zero := by
    intro hs
    obtain ⟨n, f, hf, hsum⟩ := finite_square_sum hs
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite CohRing⁰ f
    choose p hp using hb
    let a : CohRing →+* CohField := algebraMap CohRing CohField
    have hnum (i : Fin (n + 1)) : a (p i) = a (b : CohRing) * f i := by
      simpa only [Algebra.smul_def] using hp i
    have hps : ∑ i, p i * p i = 0 := by
      apply IsFractionRing.injective CohRing CohField
      change a (∑ i, p i * p i) = a 0
      simp only [map_sum, map_mul, hnum, map_zero]
      calc
        _ = ∑ i, (a (b : CohRing) * a (b : CohRing)) * (f i * f i) :=
          Finset.sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _
        _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]
    have hp₀ : p 0 = 0 := by
      apply MvPolynomial.funext
      intro x
      have he := congrArg (MvPolynomial.eval x) hps
      simp only [map_sum, map_mul, map_zero] at he ⊢
      exact (Finset.sum_mul_self_eq_zero_iff Finset.univ _).mp he 0 (Finset.mem_univ _)
    have hb₀ : a (b : CohRing) ≠ 0 := by
      exact fun h => nonZeroDivisors.coe_ne_zero b
        ((IsFractionRing.injective CohRing CohField) (h.trans (map_zero a).symm))
    have hzero : a (b : CohRing) * f 0 = 0 := by
      rw [← hnum, hp₀, map_zero]
    exact hf ((mul_eq_zero.mp hzero).resolve_left hb₀)

end SkewRestorationBash
