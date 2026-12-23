/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The coarse grading of the stationary packet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` ("grade independent
coarse letters by `wt_c(H_i) = i`, holding the neutral fine coordinates fixed"): the letters
`H_i`, `0 < i ≤ M`, are algebraically independent over the neutral field, so the polynomial ring
`K[H_1, …, H_M]` carries the weight grading `wt(H_i) = i`.  The returned series
`R(u) = ϑ + ∑_i H_i u^i` is invariant under `H_i ↦ λ^i H_i`, `u ↦ λ⁻¹ u`, so the coefficient of
`u^m` in any function of `R(u) - ϑ` is homogeneous of weight `m`.

* `gradedLetterSeries`: `L(u) = ∑_i X_i u^{wt i}` over `K[X_i]`.
* `coeff_gradedLetterSeries_pow`: `[u^m] L(u)^k` is weighted homogeneous of weight `m`.
* `coeff_gradedLetterSeries_pow_component`: the weight-`n` component of `[u^m] L^k` is itself if `n = m`
  and zero otherwise.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries MvPolynomial

variable {K : Type*} [CommRing K] {ι : Type*} [Fintype ι]

/-- The letter series `L(u) = ∑_i X_i u^{wt i}` of the returned series beyond the clock. -/
noncomputable def gradedLetterSeries (wt : ι → ℕ) : PowerSeries (MvPolynomial ι K) :=
  ∑ i, PowerSeries.monomial (wt i) (MvPolynomial.X i)

theorem coeff_gradedLetterSeries (wt : ι → ℕ) (q : ℕ) :
    PowerSeries.coeff q (gradedLetterSeries (K := K) wt) =
      ∑ i, if wt i = q then (MvPolynomial.X i : MvPolynomial ι K) else 0 := by
  classical
  unfold gradedLetterSeries
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_monomial]
  simp [eq_comm]

theorem isWeightedHomogeneous_coeff_gradedLetterSeries (wt : ι → ℕ) (q : ℕ) :
    IsWeightedHomogeneous wt (PowerSeries.coeff q (gradedLetterSeries (K := K) wt)) q := by
  classical
  rw [coeff_gradedLetterSeries]
  refine IsWeightedHomogeneous.sum _ _ _ fun i _ => ?_
  by_cases h : wt i = q
  · rw [if_pos h]; subst h; exact isWeightedHomogeneous_X K wt i
  · rw [if_neg h]; exact isWeightedHomogeneous_zero K wt q

/-- **`[u^m] L(u)^k` is weighted homogeneous of weight `m`.** -/
theorem coeff_gradedLetterSeries_pow (wt : ι → ℕ) (k m : ℕ) :
    IsWeightedHomogeneous wt (PowerSeries.coeff m (gradedLetterSeries (K := K) wt ^ k)) m := by
  induction k generalizing m with
  | zero =>
    rw [pow_zero, PowerSeries.coeff_one]
    by_cases hm : m = 0
    · rw [if_pos hm]; subst hm; exact isWeightedHomogeneous_one K wt
    · rw [if_neg hm]; exact isWeightedHomogeneous_zero K wt m
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    refine IsWeightedHomogeneous.sum _ _ _ fun p hp => ?_
    have := Finset.mem_antidiagonal.mp hp
    rw [← this]
    exact (ih p.1).mul (isWeightedHomogeneous_coeff_gradedLetterSeries wt p.2)

theorem coeff_gradedLetterSeries_pow_component [DecidableEq ι] (wt : ι → ℕ) (k m n : ℕ) :
    weightedHomogeneousComponent wt n (PowerSeries.coeff m (gradedLetterSeries (K := K) wt ^ k))
      = if n = m then PowerSeries.coeff m (gradedLetterSeries (K := K) wt ^ k) else 0 := by
  exact weightedHomogeneousComponent_of_mem
    ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (coeff_gradedLetterSeries_pow wt k m))

/-- **A polynomial in `L(u)` has homogeneous coefficients.**  For a polynomial `g` over `K`,
`[u^m] g(L(u))` is weighted homogeneous of weight `m`. -/
theorem coeff_gradedLetterSeries_aeval (wt : ι → ℕ) (g : Polynomial K) (m : ℕ) :
    IsWeightedHomogeneous wt (PowerSeries.coeff m
      (g.sum fun k a => PowerSeries.C (MvPolynomial.C a) * gradedLetterSeries (K := K) wt ^ k)) m := by
  unfold Polynomial.sum
  rw [map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun k _ => ?_
  rw [PowerSeries.coeff_C_mul]
  have h := coeff_gradedLetterSeries_pow (K := K) wt k m
  have hc : IsWeightedHomogeneous wt (MvPolynomial.C (g.coeff k) : MvPolynomial ι K) 0 :=
    isWeightedHomogeneous_C wt _
  simpa using hc.mul h

end SkewRibbonRecognition
