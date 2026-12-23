/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-!
# The logarithmic sum of positive multiplicities does not vanish

In the transport of a square cut between two coframe products with positive integer
multiplicities, the derivative at \(h_{q+v}\) of the coefficient of \(z^q\) is
\(-\sum_B \lambda_B/(h_v + \gamma_B)\) with \(\lambda_B > 0\) and \(\gamma_B\) independent of
\(h_v\).  The sum is not zero: the coefficient of \(h_v^{-1}\) at infinity is
\(-\sum_B \lambda_B\), which is nonzero in characteristic zero.
-/

namespace SkewRestorationBash

open Polynomial

theorem positive_multiplicity_log_sum_ne_zero {K : Type*} [Field K] [CharZero K] {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty) (lam : ι → ℕ) (hlam : ∀ i ∈ s, 0 < lam i)
    (γ : ι → K) :
    ∑ i ∈ s, (lam i : RatFunc K) / algebraMap K[X] (RatFunc K) (X + C (γ i)) ≠ 0 := by
  let q : ι → K[X] := fun i => X + C (γ i)
  have hq : ∀ i, (q i).Monic := fun i => monic_X_add_C _
  let P : K[X] := ∏ i ∈ s, q i
  let Q : ι → K[X] := fun i => ∏ j ∈ s.erase i, q j
  let N : K[X] := ∑ i ∈ s, C (lam i : K) * Q i
  let a : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  have ha : Function.Injective a := IsFractionRing.injective K[X] (RatFunc K)
  have hP : P.Monic := monic_prod_of_monic _ _ fun i _ => hq i
  have hP0 : a P ≠ 0 := (map_ne_zero_iff _ ha).mpr hP.ne_zero
  have hQ0 : ∀ i, a (Q i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ ha).mpr (monic_prod_of_monic _ _ fun j _ => hq j).ne_zero
  have hq0 : ∀ i, a (q i) ≠ 0 := fun i => (map_ne_zero_iff _ ha).mpr (hq i).ne_zero
  have hterm : ∀ i ∈ s, (lam i : RatFunc K) / a (X + C (γ i)) = a (C (lam i : K) * Q i) / a P := by
    intro i hi
    have hPe : P = q i * Q i := (Finset.mul_prod_erase s q hi).symm
    have hc : a (C (lam i : K)) = (lam i : RatFunc K) := by
      rw [map_natCast C, map_natCast a]
    rw [hPe, map_mul, map_mul, hc]
    have h1 := hq0 i
    have h2 := hQ0 i
    change (lam i : RatFunc K) / a (q i) = (lam i : RatFunc K) * a (Q i) / (a (q i) * a (Q i))
    field_simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← map_sum]
  intro h
  have hN : a N = 0 := (div_eq_zero_iff.mp h).resolve_right hP0
  have hN0 : N = 0 := (map_eq_zero_iff _ ha).mp hN
  have hcoef : N.coeff (s.card - 1) = ∑ i ∈ s, (lam i : K) := by
    simp only [N, finsetSum_coeff, coeff_C_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hm : (Q i).Monic := monic_prod_of_monic _ _ fun j _ => hq j
    have hdeg : (Q i).natDegree = s.card - 1 := by
      rw [natDegree_prod_of_monic _ _ fun j _ => hq j]
      simp [Finset.card_erase_of_mem hi, q]
    rw [← hdeg, hm.coeff_natDegree, mul_one]
  have hsum : (∑ i ∈ s, (lam i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hs
    have : ((∑ i ∈ s, lam i : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp
        (lt_of_lt_of_le (hlam i hi) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)))
    simpa using this
  rw [hN0, coeff_zero] at hcoef
  exact hsum hcoef.symm

end SkewRestorationBash
