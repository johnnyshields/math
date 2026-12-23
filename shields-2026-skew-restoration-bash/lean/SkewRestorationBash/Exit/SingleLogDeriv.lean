/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Uniqueness of simple partial fractions

Two finite families of constants whose logarithmic-derivative identity
`P' Q = Q' P` holds for `P = ∏ (X - c)`, `Q = ∏ (X - d)` are equal as multisets: the residue of
`P'/P` at `r` is the multiplicity of `r` as a root.  This is the partial-fraction uniqueness used to
recover the multiset of greatest-span head wholes from a sum of terms `1/(h_v + b_B)`.
-/

namespace SkewRestorationBash

namespace LogDeriv

open Polynomial

variable {F : Type*} [Field F] [CharZero F]

/-- `(X - r) P'` in terms of the factorization `P = (X - r)^a A`. -/
theorem mul_derivative_factor (r : F) (a : ℕ) (A : F[X]) :
    (X - C r) * derivative ((X - C r) ^ a * A) =
      (X - C r) ^ a * (C (a : F) * A + (X - C r) * derivative A) := by
  rcases a with _ | a
  · simp
  · rw [derivative_mul, derivative_pow]
    simp only [derivative_sub, derivative_X, derivative_C, sub_zero, mul_one, Nat.add_sub_cancel]
    push_cast
    ring

/-- Equal logarithmic derivatives force equal root multiplicities. -/
theorem rootMultiplicity_eq {P Q : F[X]} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (h : derivative P * Q = derivative Q * P) (r : F) :
    rootMultiplicity r P = rootMultiplicity r Q := by
  obtain ⟨A, hA, hAn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP r
  obtain ⟨B, hB, hBn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ r
  set a := rootMultiplicity r P
  set b := rootMultiplicity r Q
  have hA0 : A.eval r ≠ 0 := fun h0 => hAn (dvd_iff_isRoot.mpr h0)
  have hB0 : B.eval r ≠ 0 := fun h0 => hBn (dvd_iff_isRoot.mpr h0)
  have hP' := mul_derivative_factor r a A
  have hQ' := mul_derivative_factor r b B
  rw [← hA] at hP'
  rw [← hB] at hQ'
  have E1 : ((X - C r) * derivative P) * Q = ((X - C r) * derivative Q) * P := by
    calc ((X - C r) * derivative P) * Q = (X - C r) * (derivative P * Q) := by ring
      _ = (X - C r) * (derivative Q * P) := by rw [h]
      _ = _ := by ring
  rw [hP', hQ'] at E1
  have E2 : (X - C r) ^ a * (C (a : F) * A + (X - C r) * derivative A) * ((X - C r) ^ b * B) =
      (X - C r) ^ b * (C (b : F) * B + (X - C r) * derivative B) * ((X - C r) ^ a * A) := by
    calc _ = (X - C r) ^ a * (C (a : F) * A + (X - C r) * derivative A) * Q := by rw [← hB]
      _ = (X - C r) ^ b * (C (b : F) * B + (X - C r) * derivative B) * P := E1
      _ = _ := by rw [← hA]
  have h1 : (X - C r) ^ (a + b) * ((C (a : F) * A + (X - C r) * derivative A) * B) =
      (X - C r) ^ (a + b) * ((C (b : F) * B + (X - C r) * derivative B) * A) := by
    linear_combination E2
  have hne : (X - C r) ^ (a + b) ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero r)
  have h2 := mul_left_cancel₀ hne h1
  have h3 := congrArg (eval r) h2
  simp only [eval_mul, eval_add, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero] at h3
  have h4 : ((a : F) - b) * (A.eval r * B.eval r) = 0 := by linear_combination h3
  rcases mul_eq_zero.mp h4 with h5 | h5
  · exact_mod_cast sub_eq_zero.mp h5
  · exact absurd h5 (mul_ne_zero hA0 hB0)

/-- Equality of the logarithmic-derivative cross products of two multisets of roots forces the
multisets to agree. -/
theorem multiset_eq_of_cross (cs ds : Multiset F)
    (h : derivative (cs.map fun c => X - C c).prod * (ds.map fun c => X - C c).prod =
      derivative (ds.map fun c => X - C c).prod * (cs.map fun c => X - C c).prod) : cs = ds := by
  classical
  have hP : (cs.map fun c => X - C c).prod ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun c _ => monic_X_sub_C c).ne_zero
  have hQ : (ds.map fun c => X - C c).prod ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun c _ => monic_X_sub_C c).ne_zero
  refine Multiset.ext.mpr fun r => ?_
  have := rootMultiplicity_eq hP hQ h r
  rwa [← count_roots, ← count_roots, roots_multiset_prod_X_sub_C, roots_multiset_prod_X_sub_C] at this

/-- The logarithmic derivative of a product of linear factors is the sum of the simple fractions. -/
theorem logDeriv_prod (cs : Multiset F) :
    (algebraMap F[X] (RatFunc F) (derivative (cs.map fun c => X - C c).prod)) /
        algebraMap F[X] (RatFunc F) (cs.map fun c => X - C c).prod =
      (cs.map fun c => (algebraMap F[X] (RatFunc F) (X - C c))⁻¹).sum := by
  induction cs using Multiset.induction_on with
  | empty => simp
  | cons c s ih =>
    have hs : (s.map fun c => X - C c).prod ≠ 0 :=
      (monic_multiset_prod_of_monic _ _ fun c _ => monic_X_sub_C c).ne_zero
    have h1 : algebraMap F[X] (RatFunc F) (X - C c) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))]
      exact X_sub_C_ne_zero c
    have h2 : algebraMap F[X] (RatFunc F) (s.map fun c => X - C c).prod ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))]
      exact hs
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, derivative_mul,
      derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, map_add, map_mul]
    rw [← ih]
    field_simp

/-- Uniqueness of simple partial fractions: two sums of `1/(X - c)` over finite multisets that
agree as rational functions have the same multisets of poles. -/
theorem partial_fraction_unique (cs ds : Multiset F)
    (h : (cs.map fun c => (algebraMap F[X] (RatFunc F) (X - C c))⁻¹).sum =
      (ds.map fun c => (algebraMap F[X] (RatFunc F) (X - C c))⁻¹).sum) : cs = ds := by
  have hP : (cs.map fun c => X - C c).prod ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun c _ => monic_X_sub_C c).ne_zero
  have hQ : (ds.map fun c => X - C c).prod ≠ 0 :=
    (monic_multiset_prod_of_monic _ _ fun c _ => monic_X_sub_C c).ne_zero
  have hP' : algebraMap F[X] (RatFunc F) (cs.map fun c => X - C c).prod ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))]; exact hP
  have hQ' : algebraMap F[X] (RatFunc F) (ds.map fun c => X - C c).prod ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective F[X] (RatFunc F))]; exact hQ
  rw [← logDeriv_prod, ← logDeriv_prod, div_eq_div_iff hP' hQ'] at h
  apply multiset_eq_of_cross
  apply IsFractionRing.injective F[X] (RatFunc F)
  simpa [map_mul] using h

end LogDeriv

end SkewRestorationBash
