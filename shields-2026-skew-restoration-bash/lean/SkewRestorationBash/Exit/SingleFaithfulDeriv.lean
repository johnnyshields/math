/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SelfRotation

/-!
# A whole does not divide its top derivative

A polynomial over `ℚ` of positive total degree does not divide a nonzero partial derivative of
itself: the derivative has smaller total degree and total degree is additive in a domain.  For a
connected diagram's whole the top derivative `∂_{h_N} s_B = (-1)^{r(B)-1} κ_B` is nonzero, so the
whole does not divide it.
-/

namespace SkewRestorationBash

namespace Faithful

open MvPolynomial

theorem totalDegree_pderiv_lt {σ : Type*} [DecidableEq σ] (i : σ) {p : MvPolynomial σ ℚ}
    (h : pderiv i p ≠ 0) : (pderiv i p).totalDegree < p.totalDegree := by
  classical
  have hne : (pderiv i p).support.Nonempty := by
    rwa [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]
  obtain ⟨e, he, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun s => s.sum fun _ e => e)
  have hcoef : p.coeff (e + Finsupp.single i 1) ≠ 0 := by
    have := MvPolynomial.mem_support_iff.mp he
    rw [coeff_pderiv] at this
    intro h0
    exact this (by rw [h0, zero_mul])
  have hmem : e + Finsupp.single i 1 ∈ p.support := MvPolynomial.mem_support_iff.mpr hcoef
  have h1 := MvPolynomial.le_totalDegree hmem
  have h2 : (e + Finsupp.single i 1).sum (fun _ e => e) = (e.sum fun _ e => e) + 1 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    simp
  have h3 : (pderiv i p).totalDegree = e.sum fun _ e => e := by
    unfold MvPolynomial.totalDegree
    exact hsup
  omega

/-- A nonconstant-in-`i` polynomial over `ℚ` does not divide its own nonzero `i`-derivative. -/
theorem not_dvd_pderiv {σ : Type*} [DecidableEq σ] (i : σ) {p : MvPolynomial σ ℚ}
    (h : pderiv i p ≠ 0) : ¬ p ∣ pderiv i p := by
  intro hd
  obtain ⟨t, ht⟩ := hd
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact h (by simpa using ht)
  have hp0 : p ≠ 0 := by
    rintro rfl
    exact h (by simp)
  have := totalDegree_pderiv_lt i h
  rw [ht, totalDegree_mul_of_isDomain hp0 ht0] at this
  omega

/-- The whole of a connected diagram's profile does not divide its top derivative. -/
theorem whole_not_dvd_top_derivative {r : ℕ} (P : SkewGluing.Profile r) (N : ℕ+)
    (hN : ((N : ℕ) : ℤ) = P.xi 0) : ¬ P.schur ∣ pderiv N P.schur :=
  not_dvd_pderiv N (fun h0 => profile_top_derivative_ne_zero P N hN (by rw [h0]; simp))

end Faithful

end SkewRestorationBash
