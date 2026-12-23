-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/Residue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Monic

/-!
# The residue sum of the maximal-pole blocks is nonzero

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction
before minimality" (`app:aligned`), the paragraph after the border derivative.

The border derivative of the selected coefficient of `g_F g_{F^*}` is
`-∑_T κ(T)/Q_T` over the one or two blocks `T` attaining the maximal label, with
`Q_T/κ(T) = h_s - ω_T` and `ω_T` free of `h_s`.  Over a field of characteristic zero a sum
`∑_k 1/(X - ω_k)` of at least one such term is nonzero: after clearing denominators it is the
derivative of the monic polynomial `∏_k (X - ω_k)` of positive degree, whose leading coefficient is
the number of terms.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Polynomial

/-- The numerator of `∑_k 1/(X - ω_k)` over the common denominator `∏_k (X - ω_k)`. -/
noncomputable def residueNumerator {K : Type*} [Field K] {m : ℕ} (ω : Fin m → K) : K[X] :=
  ∑ k, ∏ j ∈ Finset.univ.erase k, (X - C (ω j))

theorem residueNumerator_eq_derivative {K : Type*} [Field K] {m : ℕ} (ω : Fin m → K) :
    residueNumerator ω = derivative (∏ k, (X - C (ω k))) := by
  rw [derivative_prod_finset]
  unfold residueNumerator
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [derivative_sub, derivative_X]

/-- **The residue sum is nonzero.**  In characteristic zero, a nonempty family of simple poles has
nonzero total residue, counted with multiplicity. -/
theorem residueNumerator_ne_zero {K : Type*} [Field K] [CharZero K] {m : ℕ} (hm : 1 ≤ m)
    (ω : Fin m → K) : residueNumerator ω ≠ 0 := by
  rw [residueNumerator_eq_derivative]
  have hmonic : (∏ k, (X - C (ω k))).Monic :=
    monic_prod_of_monic _ _ fun k _ => monic_X_sub_C (ω k)
  have hdeg : (∏ k, (X - C (ω k))).natDegree = m := by
    rw [natDegree_prod_of_monic _ _ fun k _ => monic_X_sub_C (ω k)]
    simp
  intro h
  have hc := congrArg (fun p => p.coeff (m - 1)) h
  simp only [coeff_derivative, coeff_zero] at hc
  have h1 : (m - 1 + 1) = m := by omega
  rw [h1] at hc
  have h2 : (∏ k, (X - C (ω k))).coeff m = 1 := by
    have := hmonic.coeff_natDegree
    rwa [hdeg] at this
  rw [h2, one_mul] at hc
  have : ((m - 1 : ℕ) : K) + 1 = (m : K) := by
    rw [← Nat.cast_succ]; congr 1
  rw [this] at hc
  exact (Nat.cast_ne_zero.mpr (by omega)) hc

end SkewRibbonPeriod

/-- info: 'SkewRibbonPeriod.residueNumerator_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SkewRibbonPeriod.residueNumerator_ne_zero
