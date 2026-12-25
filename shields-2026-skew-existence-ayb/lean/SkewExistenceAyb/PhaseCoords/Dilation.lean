/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# The dilation argument of `subsec:reverse-sort`

The index dilation by `-1` changes the sign of an opposed coordinate `Φ_γ(F, K; 0)` while all donor
coordinates and `K` stay fixed.  Hence a nonzero such coordinate has a nonzero derivative in one of
the variables whose sign is changed, none of which is on a donor.  The coordinate is a rational
function `p / q` in lowest terms over a field of characteristic zero.
-/

namespace SkewExistenceAyb.PhaseCoords

open MvPolynomial

variable {σ K : Type*} [Field K] [CharZero K]

/-- The sign change of the variables in `S`. -/
noncomputable def flip (S : Set σ) [DecidablePred (· ∈ S)] :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i => if i ∈ S then -X i else X i

theorem pderiv_ne_zero_of_mem_vars {i : σ} {p : MvPolynomial σ K} (h : i ∈ p.vars) :
    pderiv i p ≠ 0 := by
  classical
  obtain ⟨d, hd, hi⟩ := mem_vars_iff_mem_support i |>.1 h
  have di : d i ≠ 0 := Finsupp.mem_support_iff.1 hi
  have e : d - Finsupp.single i 1 + Finsupp.single i 1 = d :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 di))
  intro h0
  have := congrArg (fun f : MvPolynomial σ K => f.coeff (d - Finsupp.single i 1)) h0
  rw [coeff_pderiv, e] at this
  rcases mul_eq_zero.1 (this.trans (by simp)) with c | c
  · exact mem_support_iff.1 hd c
  · exact_mod_cast c

/-- A polynomial with no derivative in the variables of `S` is fixed by the sign change. -/
theorem flip_eq_self {S : Set σ} [DecidablePred (· ∈ S)] {p : MvPolynomial σ K}
    (h : ∀ i ∈ S, pderiv i p = 0) : flip S p = p := by
  have : flip S p = aeval X p := by
    refine eval₂Hom_congr' rfl (fun i hi _ => ?_) rfl
    by_cases c : i ∈ S
    · exact (pderiv_ne_zero_of_mem_vars hi (h i c)).elim
    · exact ite_eq_right c
  rw [this, aeval_X_left_apply]

omit [CharZero K] in
theorem pderiv_eq_zero_of_dvd {i : σ} {q : MvPolynomial σ K} (h : q ∣ pderiv i q) :
    pderiv i q = 0 := by
  classical
  by_contra h0
  obtain ⟨c, hc⟩ := h
  have q0 : q ≠ 0 := fun e => h0 (by rw [e, map_zero])
  have c0 : c ≠ 0 := fun e => h0 (by rw [hc, e, mul_zero])
  have deg : degreeOf i (pderiv i q) < degreeOf i q := by
    have pos : 0 < degreeOf i q := by
      refine Nat.pos_of_ne_zero fun e => h0 (pderiv_eq_zero_of_notMem_vars fun hv => ?_)
      obtain ⟨d, hd, hi⟩ := mem_vars_iff_mem_support i |>.1 hv
      have := degreeOf_eq_sup i q ▸ Finset.le_sup (f := fun d : σ →₀ ℕ => d i) hd
      exact Finsupp.mem_support_iff.1 hi (by omega)
    rw [degreeOf_lt_iff pos]
    intro m hm
    have hm' : m + Finsupp.single i 1 ∈ q.support := by
      rw [mem_support_iff, coeff_pderiv] at hm
      exact mem_support_iff.2 (left_ne_zero_of_mul hm)
    have := degreeOf_eq_sup i q ▸ Finset.le_sup (f := fun d : σ →₀ ℕ => d i) hm'
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at this
    omega
  have := degreeOf_mul_eq (n := i) q0 c0
  rw [← hc] at this
  omega

/-- **The dilation argument.**  Let `Φ = p / q` be in lowest terms and nonzero, and let the sign
change of the variables in `S` change the sign of `Φ`.  Then `Φ` has a nonzero derivative in some
variable of `S`: the numerator of that derivative does not vanish. -/
theorem exists_pderiv_of_odd {S : Set σ} [DecidablePred (· ∈ S)] {p q : MvPolynomial σ K}
    (p0 : p ≠ 0) (q0 : q ≠ 0) (cop : IsRelPrime p q)
    (odd : flip S p * q = -(p * flip S q)) :
    ∃ i ∈ S, pderiv i p * q - p * pderiv i q ≠ 0 := by
  by_contra h
  push Not at h
  have zero : ∀ i ∈ S, pderiv i p = 0 ∧ pderiv i q = 0 := by
    intro i hi
    have e := sub_eq_zero.1 (h i hi)
    have d : q ∣ p * pderiv i q := e ▸ dvd_mul_left q _
    have hq := pderiv_eq_zero_of_dvd (cop.symm.dvd_of_dvd_mul_left d)
    rw [hq, mul_zero, mul_eq_zero] at e
    exact ⟨e.resolve_right q0, hq⟩
  rw [flip_eq_self fun i hi => (zero i hi).1, flip_eq_self fun i hi => (zero i hi).2,
    eq_neg_iff_add_eq_zero, ← two_mul] at odd
  have two : (2 : MvPolynomial σ K) ≠ 0 := by
    rw [← map_ofNat C 2, Ne, C_eq_zero]
    exact two_ne_zero
  exact (mul_ne_zero two (mul_ne_zero p0 q0)) odd

end SkewExistenceAyb.PhaseCoords
