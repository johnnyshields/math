/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBoardDeriv
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Equal logarithmic derivatives give proportional polynomials

Two nonzero polynomials over `ℚ` with `P · ∂_t R = R · ∂_t P` for every variable `t` are
proportional by a nonzero rational constant.  The proof removes the gcd, so that the cofactors are
coprime and satisfy the same identity, shows that each cofactor divides its own partial
derivatives, and concludes by a total-degree count that all partials of each cofactor vanish.
-/

open MvPolynomial

namespace SkewRestorationBash

/-- A partial derivative lowers the total degree. -/
theorem totalDegree_pderiv_lt {σ K : Type*} [DecidableEq σ] [Field K] [CharZero K]
    (q : MvPolynomial σ K) (t : σ) (h : pderiv t q ≠ 0) :
    (pderiv t q).totalDegree < q.totalDegree := by
  have hdeg : ∀ m : σ →₀ ℕ, ((m + Finsupp.single t 1).sum fun _ e => e) =
      (m.sum fun _ e => e) + 1 := by
    intro m
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  have hsub : ∀ m ∈ (pderiv t q).support, (m.sum fun _ e => e) + 1 ≤ q.totalDegree := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_pderiv] at hm
    have hq : m + Finsupp.single t 1 ∈ q.support := by
      rw [MvPolynomial.mem_support_iff]
      exact left_ne_zero_of_mul hm
    have := MvPolynomial.le_totalDegree hq
    rw [hdeg] at this
    exact this
  have hne : (pderiv t q).support.Nonempty := MvPolynomial.support_nonempty.mpr h
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup _ hne (fun s : σ →₀ ℕ => s.sum fun _ e => e)
  have := hsub m hm
  have h2 : (pderiv t q).totalDegree = m.sum fun _ e => e := hmax
  omega

/-- Equal logarithmic derivatives in every variable give proportional polynomials. -/
theorem proportional_of_pderiv_log_eq {σ : Type*} [DecidableEq σ] (P R : MvPolynomial σ ℚ)
    (hP : P ≠ 0) (hR : R ≠ 0) (h : ∀ t, P * pderiv t R = R * pderiv t P) :
    ∃ c : ℚ, P = C c * R := by
  classical
  let _ : GCDMonoid (MvPolynomial σ ℚ) := UniqueFactorizationMonoid.toGCDMonoid _
  set g := gcd P R with hg
  obtain ⟨p, hp⟩ := gcd_dvd_left P R
  obtain ⟨r, hr⟩ := gcd_dvd_right P R
  rw [← hg] at hp hr
  have hg0 : g ≠ 0 := by
    intro h0
    exact hP ((gcd_eq_zero_iff P R).mp (hg ▸ h0)).1
  have hp0 : p ≠ 0 := fun h0 => hP (by rw [hp, h0, mul_zero])
  have hr0 : r ≠ 0 := fun h0 => hR (by rw [hr, h0, mul_zero])
  have hcop : IsRelPrime p r := by
    intro d hdp hdr
    have h1 : g * d ∣ gcd P R := dvd_gcd (by rw [hp]; exact mul_dvd_mul_left g hdp)
      (by rw [hr]; exact mul_dvd_mul_left g hdr)
    rw [← hg] at h1
    have h2 : g * d ∣ g * 1 := by simpa using h1
    exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hg0).mp h2)
  have hkey : ∀ t, p * pderiv t r = r * pderiv t p := by
    intro t
    have e := h t
    rw [hp, hr, pderiv_mul, pderiv_mul] at e
    have : (g * g) * (p * pderiv t r) = (g * g) * (r * pderiv t p) := by linear_combination e
    exact mul_left_cancel₀ (mul_ne_zero hg0 hg0) this
  have hconst : ∀ (q s : MvPolynomial σ ℚ), q ≠ 0 → IsRelPrime q s →
      (∀ t, s * pderiv t q = q * pderiv t s) → q = C (q.coeff 0) := by
    intro q s hq hqs hk
    apply eq_C_of_pderiv_eq_zero
    intro t
    by_contra hne
    have hdvd : q ∣ pderiv t q := by
      apply hqs.dvd_of_dvd_mul_left (z := pderiv t q) (y := s)
      exact ⟨pderiv t s, hk t⟩
    have := totalDegree_le_of_dvd_of_isDomain hdvd hne
    exact absurd (totalDegree_pderiv_lt q t hne) (not_lt.mpr this)
  have hrC := hconst r p hr0 hcop.symm (fun t => hkey t)
  have hpC := hconst p r hp0 hcop (fun t => (hkey t).symm)
  have hb : r.coeff 0 ≠ 0 := by
    intro h0
    apply hr0
    rw [hrC, h0, map_zero]
  refine ⟨p.coeff 0 / r.coeff 0, ?_⟩
  rw [hp, hr]
  nth_rewrite 1 [hpC]
  nth_rewrite 2 [hrC]
  rw [div_eq_mul_inv, C_mul]
  have : C (r.coeff 0)⁻¹ * C (r.coeff 0) = (1 : MvPolynomial σ ℚ) := by
    rw [← C_mul, inv_mul_cancel₀ hb, C_1]
  calc g * C (p.coeff 0) = g * (C (p.coeff 0) * (C (r.coeff 0)⁻¹ * C (r.coeff 0))) := by
        rw [this, mul_one]
    _ = _ := by ring

/-- Two proportional integral polynomials, each with a coefficient equal to one, are
proportional by `±1`; if the first has nonnegative coefficients the constant is one. -/
theorem proportional_const_eq_one {σ : Type*} (P R : MvPolynomial σ ℚ) (c : ℚ)
    (hPR : P = C c * R) (hP : ∀ m, ∃ z : ℤ, P.coeff m = z) (hR : ∀ m, ∃ z : ℤ, R.coeff m = z)
    (hP1 : ∃ m, P.coeff m = 1) (hR1 : ∃ m, R.coeff m = 1) (hnn : ∀ m, 0 ≤ P.coeff m) :
    c = 1 := by
  obtain ⟨m0, h0⟩ := hP1
  obtain ⟨m1, h1⟩ := hR1
  obtain ⟨z, hz⟩ := hR m0
  obtain ⟨w, hw⟩ := hP m1
  have e0 : P.coeff m0 = c * R.coeff m0 := by rw [hPR, coeff_C_mul]
  have e1 : P.coeff m1 = c * R.coeff m1 := by rw [hPR, coeff_C_mul]
  rw [h0, hz] at e0
  rw [h1, mul_one, hw] at e1
  have hmul : (w : ℤ) * z = 1 := by
    have : (w : ℚ) * z = 1 := by rw [e1]; exact e0.symm
    exact_mod_cast this
  have hc : c = w := e1.symm
  have hnn1 := hnn m1
  rw [hw] at hnn1
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h | h
  · rw [hc, h]; simp
  · exfalso
    rw [h] at hnn1
    norm_num at hnn1

/-- Two proportional integral polynomials, each with a coefficient equal to `±1`, are
proportional by `±1`; a rational point where both are positive makes the constant `1`. -/
theorem proportional_const_eq_one_of_pos {σ : Type*} (P R : MvPolynomial σ ℚ) (c : ℚ)
    (hPR : P = C c * R) (hP : ∀ m, ∃ z : ℤ, P.coeff m = z) (hR : ∀ m, ∃ z : ℤ, R.coeff m = z)
    (hP1 : ∃ m, P.coeff m = 1 ∨ P.coeff m = -1) (hR1 : ∃ m, R.coeff m = 1 ∨ R.coeff m = -1)
    (a : σ → ℚ) (hPa : 0 < MvPolynomial.eval a P) (hRa : 0 < MvPolynomial.eval a R) :
    c = 1 := by
  obtain ⟨m0, h0⟩ := hP1
  obtain ⟨m1, h1⟩ := hR1
  obtain ⟨z, hz⟩ := hR m0
  obtain ⟨w, hw⟩ := hP m1
  have e0 : P.coeff m0 = c * R.coeff m0 := by rw [hPR, coeff_C_mul]
  have e1 : P.coeff m1 = c * R.coeff m1 := by rw [hPR, coeff_C_mul]
  rw [hz] at e0
  rw [hw] at e1
  have hcpos : 0 < c := by
    have : MvPolynomial.eval a P = c * MvPolynomial.eval a R := by
      rw [hPR, map_mul, MvPolynomial.eval_C]
    rw [this] at hPa
    exact pos_of_mul_pos_left hPa hRa.le
  -- `c` is an integer: `c = w * R.coeff m1` with `R.coeff m1 = ±1`
  obtain ⟨k, hk⟩ : ∃ k : ℤ, c = k := by
    rcases h1 with h1 | h1
    · rw [h1, mul_one] at e1
      exact ⟨w, e1.symm⟩
    · rw [h1] at e1
      exact ⟨-w, by push_cast; linarith⟩
  rw [hk] at e0 hcpos
  have hmul : k * z = 1 ∨ k * z = -1 := by
    rcases h0 with h0 | h0
    · left; rw [h0] at e0; exact_mod_cast e0.symm
    · right; rw [h0] at e0; exact_mod_cast e0.symm
  have hk1 : k = 1 ∨ k = -1 := by
    rcases hmul with h | h
    · exact Int.eq_one_or_neg_one_of_mul_eq_one h
    · have : k * (-z) = 1 := by linarith
      exact Int.eq_one_or_neg_one_of_mul_eq_one this
  have hkpos : (0 : ℤ) < k := by exact_mod_cast hcpos
  rcases hk1 with h | h
  · rw [hk, h]; simp
  · omega
