/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The coefficient of the double pole

Entries of the form \(a_i/(X-\alpha)+r_i\) with \(r_i\) regular at \(\alpha\) are written over one
common denominator \((X-\alpha)Q\), \(Q(\alpha)\ne0\).  If \(\sum x_i^2=\omega\sum x_i\) with
\(\omega=b/(X-\alpha)+s\), clearing denominators and evaluating at \(\alpha\) gives
\(\sum a_i^2=b\sum a_i\).
-/

namespace SkewRestorationBash

open Polynomial

theorem double_residue_poly {K : Type*} [Field K] (α : K) (m : ℕ) (a : Fin m → K) (b : K)
    (Q : K[X]) (hQ : Q.eval α ≠ 0) (N : Fin m → K[X]) (M : K[X])
    (hN : ∀ i, (N i).eval α = a i * Q.eval α) (hM : M.eval α = b * Q.eval α)
    (h : ∑ i, (N i) ^ 2 = ∑ i, N i * M) : ∑ i, a i ^ 2 = b * ∑ i, a i := by
  have := congrArg (Polynomial.eval α) h
  simp only [eval_finset_sum, eval_pow, eval_mul, hN, hM] at this
  set q := Q.eval α with hq
  have e1 : ∑ i, (a i * q) ^ 2 = q ^ 2 * ∑ i, a i ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, (a i * q) * (b * q) = q ^ 2 * (b * ∑ i, a i) := by
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2] at this
  exact mul_left_cancel₀ (pow_ne_zero 2 hQ) this

/-- The same, with the entries as rational functions over the common denominator
\((X-\alpha)Q\). -/
theorem double_residue_ratfunc {K : Type*} [Field K] (α : K) (m : ℕ) (a : Fin m → K) (b : K)
    (Q : K[X]) (hQ : Q.eval α ≠ 0) (N : Fin m → K[X]) (M : K[X])
    (hN : ∀ i, (N i).eval α = a i * Q.eval α) (hM : M.eval α = b * Q.eval α)
    (x : Fin m → RatFunc K) (ω : RatFunc K)
    (hx : ∀ i, x i = algebraMap K[X] (RatFunc K) (N i) /
      algebraMap K[X] (RatFunc K) ((X - C α) * Q))
    (hω : ω = algebraMap K[X] (RatFunc K) M / algebraMap K[X] (RatFunc K) ((X - C α) * Q))
    (h : ∑ i, x i ^ 2 = ∑ i, x i * ω) : ∑ i, a i ^ 2 = b * ∑ i, a i := by
  have hD : algebraMap K[X] (RatFunc K) ((X - C α) * Q) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
    exact mul_ne_zero (X_sub_C_ne_zero α) (fun h0 => hQ (by rw [h0]; simp))
  set D := algebraMap K[X] (RatFunc K) ((X - C α) * Q) with hDdef
  have hxD : ∀ i, algebraMap K[X] (RatFunc K) (N i) = x i * D := fun i => by
    rw [hx i]; field_simp
  have hωD : algebraMap K[X] (RatFunc K) M = ω * D := by
    rw [hω]; field_simp
  refine double_residue_poly α m a b Q hQ N M hN hM ?_
  apply IsFractionRing.injective K[X] (RatFunc K)
  simp only [map_sum, map_pow, map_mul, hxD, hωD]
  calc ∑ i, (x i * D) ^ 2 = D ^ 2 * ∑ i, x i ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    _ = D ^ 2 * ∑ i, x i * ω := by rw [h]
    _ = ∑ i, (x i * D) * (ω * D) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

end SkewRestorationBash
