/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED from SkewRestorationBash/PhysicalField.lean (`coh_field_isFormallyReal` and the
-- private `finite_square_sum`), generalized from `MvPolynomial ℕ ℚ` to `MvPolynomial σ ℚ`.
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.RingTheory.Localization.Integer
import SkewRestorationBash.Exit.MultipleRealLift
import SkewCornerDescent.Matrix.NormalPolynomialChart
import SkewRestorationBash.Exit.MultipleConstRun
import SkewCornerDescent.Matrix.SelectedCoordinate

/-!
# The residue field is formally real

The coefficient field `OtherField N` of a selected prime is the fraction field of the polynomial ring
over `ℚ` in every generator but the selected one, so it is formally real: a rational function field
over `ℚ`.  Hence the greatest-offset argument runs directly in the residue field, and no lift of the
low matrices to a subfield is needed (`run_upper_zero_const` applies to `OtherField c.top`).
-/

namespace SkewRestorationBash

open scoped nonZeroDivisors

private theorem finite_square_sum' {K : Type*} [Semiring K] {x : K} (hx : IsSumNonzeroSq x) :
    ∃ (n : ℕ) (f : Fin (n + 1) → K), f 0 ≠ 0 ∧ ∑ i, f i * f i = x := by
  induction hx with
  | @sq a ha => exact ⟨0, fun _ => a, ha, by simp⟩
  | @sq_add a s ha hs ih =>
    obtain ⟨n, f, _, hf⟩ := ih
    refine ⟨n + 1, Fin.cons a f, ?_, ?_⟩
    · simpa using ha
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hf]

/-- **The fraction field of a rational polynomial ring is formally real.** -/
theorem fractionRing_mvPolynomial_isFormallyReal (σ : Type*) :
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

/-- **The residue field of a selected prime is formally real.** -/
theorem otherField_isFormallyReal (N : ℕ+) : IsFormallyReal (SkewCornerDescent.Matrix.OtherField N) :=
  fractionRing_mvPolynomial_isFormallyReal _

/-- **The constant-reference run returns every entry on and above the diagonal, in the residue.** -/
theorem run_upper_zero_residue {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    (c : SkewCornerDescent.Matrix.SelectedCoordinate X hX) {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) (SkewCornerDescent.Matrix.OtherField c.top))
    (F : Matrix (Fin d) (Fin d) (SkewCornerDescent.Matrix.OtherField c.top)) (s L : ℕ)
    (h₀ : A s = F)
    (hE : ∀ q < d, (∀ i ∈ Finset.range L, ∀ a b : Fin d, a.val + q < b.val →
        ((A (s + i + 1) - F) - (A (s + i) - F)) a b = 0) →
      ∑ i ∈ Finset.range L, tracePair (ordinaryStrideShift _ d q) (ordinaryStrideShift _ d q)
        ((A (s + i + 1) - F) - (A (s + i) - F)) ((A (s + i + 1) - F) - (A (s + i) - F)) = 0) :
    ∀ i ≤ L, ∀ a b : Fin d, a.val ≤ b.val → (A (s + i) - F) a b = 0 := by
  haveI := otherField_isFormallyReal c.top
  exact run_upper_zero_const A F s L h₀ hE

end SkewRestorationBash
