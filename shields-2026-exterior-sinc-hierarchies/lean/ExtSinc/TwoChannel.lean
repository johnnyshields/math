/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib

/-!
# The two conjugate channels, and the positive inner product

§9 `lem:bulk-two-channel` of `../shields-2026-exterior-sinc-hierarchies.tex` concludes with
`eq:staircase-bulk-phase`,
\[
  D_{n,k}(p)=2A_r(p)\,|\mathfrak R_{k,+}(p)|^{-n}
    \bigl(\cos(n\vartheta_r(p)+\delta_r(p))+\mathcal E_n(p)\bigr),
\]
and the cosine is not an approximation: the two dominant contributions are **conjugate**, so their
sum is twice a real part, and a real part in polar form *is* an amplitude times a cosine.  That
identity is `two_channel_cos`, and it is what turns the exterior asymptotic into the
`ClockData` that `BulkClock` consumes — `G_n = cos Ψ_n + E_n` with `Ψ_n = nϑ + δ`.

§9 `lem:staircase-boundary-pair` also reads off that the inner product `Π_{k-1}(p)` is positive
because "the first `k-1` roots consist of positive real roots and complete conjugate pairs".  That
is `prod_real_and_conj_pairs`: such a multiset has product `∏(real part) · |∏(pair half)|²`,
manifestly a positive real.

What is **not** proved is the geometry these are applied to — that the level set of
`f(t) = 1 - 1/p` splits that way, with a unique simple conjugate pair at modulus ranks `k, k+1`.
That is the real-lobe argument, and it enters as hypotheses.

## Main results

* `two_channel_cos` — **conjugate channels sum to an amplitude times a cosine**.
* `two_channel_clockFn` — and the normalized sum is exactly `BulkClock`'s `cos Ψ_n`.
* `prod_real_and_conj_pairs`, `prod_real_and_conj_pairs_pos` — the inner product is positive.

Sorry-free.
-/

open Complex

namespace ExtSinc

/-! ### The two channels -/

/-- **Conjugate channels sum to a cosine.**  `A ζ^n + \overline{A ζ^n} = 2\,\mathrm{Re}(Aζ^n)`, and
in polar form that real part is the amplitude times `cos(δ + nφ)`.  Nothing is approximated: this
is an identity, and it is where `eq:staircase-bulk-phase`'s cosine comes from. -/
theorem two_channel_cos (Ar rr δ φ : ℝ) (n : ℕ) :
    ((Ar : ℂ) * Complex.exp ((δ : ℂ) * I)) * ((rr : ℂ) * Complex.exp ((φ : ℂ) * I)) ^ n
      + (starRingEnd ℂ) (((Ar : ℂ) * Complex.exp ((δ : ℂ) * I))
          * ((rr : ℂ) * Complex.exp ((φ : ℂ) * I)) ^ n)
      = ((2 * (Ar * rr ^ n) * Real.cos (δ + n * φ) : ℝ) : ℂ) := by
  have hz : ((Ar : ℂ) * Complex.exp ((δ : ℂ) * I)) * ((rr : ℂ) * Complex.exp ((φ : ℂ) * I)) ^ n
      = ((Ar * rr ^ n : ℝ) : ℂ) * Complex.exp (((δ + n * φ : ℝ) : ℂ) * I) := by
    rw [mul_pow, ← Complex.exp_nat_mul]
    push_cast
    rw [show ((δ : ℂ) + (n : ℂ) * (φ : ℂ)) * I = (δ : ℂ) * I + (n : ℂ) * ((φ : ℂ) * I) by ring,
      Complex.exp_add]
    ring
  rw [hz, Complex.add_conj]
  congr 1
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  ring

/-- The normalized two-channel sum is exactly the `cos Ψ_n` of `BulkClock`'s `ClockData`, with
`Ψ_n = nφ + δ`.  Dividing by the amplitude is what makes the clock law's data. -/
theorem two_channel_clockFn (Ar rr δ φ : ℝ) (hAr : Ar ≠ 0) (hrr : rr ≠ 0) (n : ℕ) :
    (((Ar : ℂ) * Complex.exp ((δ : ℂ) * I)) * ((rr : ℂ) * Complex.exp ((φ : ℂ) * I)) ^ n
        + (starRingEnd ℂ) (((Ar : ℂ) * Complex.exp ((δ : ℂ) * I))
            * ((rr : ℂ) * Complex.exp ((φ : ℂ) * I)) ^ n))
      / ((2 * (Ar * rr ^ n) : ℝ) : ℂ)
      = ((Real.cos ((n : ℝ) * φ + δ) : ℝ) : ℂ) := by
  have h2A : (2 * (Ar * rr ^ n) : ℝ) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero hAr (pow_ne_zero n hrr))
  rw [two_channel_cos, ← Complex.ofReal_div]
  congr 1
  rw [mul_div_cancel_left₀ _ h2A, add_comm]

/-! ### The inner product -/

/-- **A multiset of positive reals and complete conjugate pairs has a real product**, equal to the
reals' product times the squared modulus of the pairs' half. -/
theorem prod_real_and_conj_pairs (rs : Multiset ℝ) (cs : Multiset ℂ) :
    ((rs.map (fun x : ℝ => (x : ℂ))) + (cs + cs.map (starRingEnd ℂ))).prod
      = ((rs.prod * Complex.normSq cs.prod : ℝ) : ℂ) := by
  rw [Multiset.prod_add, Multiset.prod_add]
  have h1 : (rs.map (fun x : ℝ => (x : ℂ))).prod = ((rs.prod : ℝ) : ℂ) := by
    simpa using Multiset.prod_hom rs (Complex.ofRealHom : ℝ →+* ℂ)
  have h2 : (cs.map (starRingEnd ℂ)).prod = (starRingEnd ℂ) cs.prod :=
    Multiset.prod_hom cs (starRingEnd ℂ)
  rw [h1, h2, Complex.mul_conj]
  push_cast
  ring

/-- — and that product is positive when the reals are positive and the pairs nondegenerate, which
is `lem:staircase-boundary-pair`'s `Π_{k-1}(p) > 0`. -/
theorem prod_real_and_conj_pairs_pos {rs : Multiset ℝ} {cs : Multiset ℂ}
    (hrs : ∀ x ∈ rs, 0 < x) (hcs : ∀ z ∈ cs, z ≠ 0) :
    0 < rs.prod * Complex.normSq cs.prod := by
  refine mul_pos (Multiset.prod_pos hrs) (Complex.normSq_pos.mpr ?_)
  exact Multiset.prod_ne_zero fun h => hcs 0 h rfl

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.two_channel_cos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms two_channel_cos

/--
info: 'ExtSinc.prod_real_and_conj_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prod_real_and_conj_pairs

/--
info: 'ExtSinc.prod_real_and_conj_pairs_pos' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms prod_real_and_conj_pairs_pos

end ExtSinc
