/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/LogDerivKernel.lean (border matching and window readout)
import Mathlib

/-!
# Equal logarithmic derivatives determine a polynomial up to a rational scalar

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "the logarithmic derivatives determine the element up to a
scalar".

For nonzero polynomials `A`, `B` over `ℚ` in any set of variables, if `B ∂_i A = A ∂_i B` for
every variable `i`, then `A = κ B` for a rational `κ`.  The proof reduces `A = c a`, `B = c b` with
`a`, `b` relatively prime, so `a ∣ ∂_i a`, and a degree count in `x_i` gives `∂_i a = 0`; a
polynomial with all partial derivatives zero is constant (characteristic zero).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open MvPolynomial

variable {σ : Type*} [DecidableEq σ]

/-- The coefficient formula for a partial derivative. -/
theorem coeff_pderiv' (i : σ) (p : MvPolynomial σ ℚ) (d : σ →₀ ℕ) :
    (pderiv i p).coeff d = p.coeff (d + Finsupp.single i 1) * ((d i : ℚ) + 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases hd : s - Finsupp.single i 1 = d
    · by_cases hi : s i = 0
      · have hne : s ≠ d + Finsupp.single i 1 := by
          intro e
          have := congrArg (fun f => f i) e
          simp at this
          omega
        simp [hd, hne, hi]
      · have e : s = d + Finsupp.single i 1 := by
          rw [← hd]
          ext j
          by_cases hj : j = i
          · subst hj; simp; omega
          · simp [hj]
        have h3 : s i = d i + 1 := by
          rw [e]; simp
        have h4 : (if s = d + Finsupp.single i 1 then a else 0) = a := by simp [e]
        have h5 : (if s - Finsupp.single i 1 = d then a * (s i : ℚ) else 0) = a * (s i : ℚ) := by
          simp [hd]
        rw [h4, h5, h3]
        push_cast; ring
    · have hne : s ≠ d + Finsupp.single i 1 := by
        intro e; apply hd; rw [e]; ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp
      simp [hd, hne]
  | add p q hp hq => simp [hp, hq, add_mul]

/-- A polynomial with all partial derivatives zero is constant. -/
theorem eq_C_of_pderiv_eq_zero (a : MvPolynomial σ ℚ) (h : ∀ i, pderiv i a = 0) :
    ∃ c : ℚ, a = C c := by
  refine ⟨a.coeff 0, ?_⟩
  ext s
  rw [coeff_C]
  by_cases hs : s = 0
  · subst hs; simp
  · simp only [Ne.symm hs, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i, s i ≠ 0 := by
      by_contra hcon
      exact hs (Finsupp.ext fun j => by by_contra hj; exact hcon ⟨j, hj⟩)
    have := coeff_pderiv' i a (s - Finsupp.single i 1)
    rw [h i] at this
    have h0 : ((0 : MvPolynomial σ ℚ).coeff (s - Finsupp.single i 1)) = 0 := by simp
    rw [h0] at this
    have e : s - Finsupp.single i 1 + Finsupp.single i 1 = s := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [hj]
    rw [e] at this
    have hpos : (((s - Finsupp.single i 1 : σ →₀ ℕ) i : ℕ) : ℚ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.mp this.symm).resolve_right hpos

/-- If `pderiv i a ≠ 0` its degree in `x_i` is smaller than that of `a`. -/
theorem degreeOf_pderiv_lt (i : σ) (a : MvPolynomial σ ℚ) (h : pderiv i a ≠ 0) :
    degreeOf i (pderiv i a) < degreeOf i a := by
  have key : ∀ s ∈ (pderiv i a).support, s i < degreeOf i a := by
    intro s hs
    rw [mem_support_iff, coeff_pderiv'] at hs
    have h1 : a.coeff (s + Finsupp.single i 1) ≠ 0 := fun e => hs (by rw [e, zero_mul])
    have := le_degreeOf_of_mem_support i (mem_support_iff.mpr h1)
    simp at this
    omega
  obtain ⟨s0, hs0⟩ : (pderiv i a).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro e; apply h; exact support_eq_empty.mp e
  have hpos : 0 < degreeOf i a := lt_of_le_of_lt (Nat.zero_le _) (key s0 hs0)
  exact (degreeOf_lt_iff hpos).mpr key

/-- A derivative divisible by the polynomial itself is zero. -/
theorem pderiv_eq_zero_of_dvd (i : σ) (a : MvPolynomial σ ℚ) (ha : a ≠ 0)
    (hd : a ∣ pderiv i a) : pderiv i a = 0 := by
  by_contra h
  obtain ⟨q, hq⟩ := hd
  have hq0 : q ≠ 0 := by rintro rfl; exact h (by simpa using hq)
  have := degreeOf_pderiv_lt i a h
  rw [hq, degreeOf_mul_eq ha hq0] at this
  omega

/-- **Equal logarithmic derivatives give proportional polynomials.** -/
theorem proportional_of_logDeriv (A B : MvPolynomial σ ℚ) (hA : A ≠ 0) (hB : B ≠ 0)
    (h : ∀ i, B * pderiv i A = A * pderiv i B) : ∃ κ : ℚ, κ ≠ 0 ∧ A = C κ * B := by
  obtain ⟨a, b, c, hab, hca, hcb⟩ := UniqueFactorizationMonoid.exists_reduced_factors A hA B
  have hc : c ≠ 0 := by rintro rfl; exact hA (by rw [← hca]; simp)
  have ha : a ≠ 0 := by rintro rfl; exact hA (by rw [← hca]; simp)
  have hb : b ≠ 0 := by rintro rfl; exact hB (by rw [← hcb]; simp)
  have key : ∀ i, b * pderiv i a = a * pderiv i b := by
    intro i
    have e := h i
    rw [← hca, ← hcb, pderiv_mul, pderiv_mul] at e
    have e2 : c * c * (b * pderiv i a - a * pderiv i b) = 0 := by linear_combination e
    have := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hc hc)
    exact sub_eq_zero.mp this
  have hda : ∀ i, pderiv i a = 0 := fun i =>
    pderiv_eq_zero_of_dvd i a ha (hab.dvd_of_dvd_mul_left ⟨pderiv i b, key i⟩)
  have hdb : ∀ i, pderiv i b = 0 := fun i =>
    pderiv_eq_zero_of_dvd i b hb (hab.symm.dvd_of_dvd_mul_left ⟨pderiv i a, (key i).symm⟩)
  obtain ⟨α, hα⟩ := eq_C_of_pderiv_eq_zero a hda
  obtain ⟨β, hβ⟩ := eq_C_of_pderiv_eq_zero b hdb
  have hα0 : α ≠ 0 := by rintro rfl; exact ha (by rw [hα]; simp)
  have hβ0 : β ≠ 0 := by rintro rfl; exact hb (by rw [hβ]; simp)
  refine ⟨α / β, div_ne_zero hα0 hβ0, ?_⟩
  rw [← hca, ← hcb, hα, hβ, show C (α / β) * (c * C β) = c * (C (α / β) * C β) by ring, ← C_mul,
    div_mul_cancel₀ _ hβ0]

end SkewRestorationClock.Ribbon
