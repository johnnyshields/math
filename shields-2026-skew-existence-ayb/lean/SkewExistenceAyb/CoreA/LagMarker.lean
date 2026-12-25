/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Diagonals
import SkewExistenceAyb.Boundary.Euler
import SkewExistenceAyb.Boundary.Letters

/-!
# The lag marker

`lem:lag-marker`.  In the polynomial case of `eq:lag-polynomial` a row `p = D + δ` of `X` which
vanishes on its visible columns and at the input `D + J₀` vanishes entirely.

The polynomial case is taken as data, `PolynomialCase`: a domain `A` with a derivation, mapped
into the field of letters so that the derivation is the direction of the proof, in which
`c_p = r P` with `r` (the value `R[D]`) a prime which does not divide the multiples of its own
derivative.
-/

namespace SkewExistenceAyb

open Finset SkewGluing
open PowerSeries (coeff)

/-- **The prime test.**  If `r` is prime, divides no positive multiple of `d r`, and `r P` is
killed by the derivation `d`, then `P = 0`. -/
theorem eq_zero_of_derivation_prime_mul {A : Type*} [CommRing A] [IsDomain A] [WfDvdMonoid A]
    (d : A → A) (dmul : ∀ x y, d (x * y) = d x * y + x * d y)
    {r P : A} (hr : Prime r) (hdr : ∀ n : ℕ, 0 < n → ¬r ∣ (n : A) * d r) (h : d (r * P) = 0) :
    P = 0 := by
  by_contra hP
  have pow : ∀ m : ℕ, d (r ^ (m + 1)) = ((m + 1 : ℕ) : A) * r ^ m * d r := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ r (m + 1), dmul, ih]
      push_cast
      ring
  obtain ⟨m, Q, hQ, hPQ⟩ := WfDvdMonoid.max_power_factor hP hr.irreducible
  have e : r * P = r ^ (m + 1) * Q := by
    rw [hPQ, pow_succ]
    ring
  rw [e, dmul, pow] at h
  have h' : r ^ m * (((m + 1 : ℕ) : A) * d r * Q + r * d Q) = 0 := by
    rw [← h, pow_succ]
    ring
  have h2 := (mul_eq_zero.1 h').resolve_left (pow_ne_zero _ hr.ne_zero)
  have h3 : r ∣ ((m + 1 : ℕ) : A) * d r * Q := by
    rw [eq_neg_of_add_eq_zero_left h2]
    exact (dvd_mul_right r _).neg_right
  rcases hr.dvd_or_dvd h3 with h4 | h4
  exacts [hdr _ (Nat.succ_pos m) h4, hQ h4]

namespace Coequal

variable {F G : Diagram} {N : ℕ}

/-- The coefficient `c_p = [z^p] log R`, `R = U_G / U_F`, for `p > 0`. -/
noncomputable def logCoeff (h : Coequal F G N) (p : ℕ) : HField :=
  (coeff p (zlog h.right) - coeff p (zlog h.left)) / p

/-- The direction `∑_{i ≤ δ - J₀} [z^i] W⁻¹ ∂_{h_{D+J₀+i}}` of the proof of `lem:lag-marker`. -/
noncomputable def markerDirection (h : Coequal F G N) (D J₀ δ : ℕ) (x : HField) : HField :=
  ∑ i ∈ range (δ - J₀ + 1), coeff i (wS h.left)⁻¹ * dh (D + J₀ + i).toPNat' x

private theorem dh_logCoeff (h : Coequal F G N) (ℓ : ℕ+) {p : ℕ} (hp : 0 < p) :
    dh ℓ (h.logCoeff p) = coeff p (qS h.right ℓ) - coeff p (qS h.left ℓ) := by
  have hp' : (p : HField) ≠ 0 := Nat.cast_ne_zero.2 hp.ne'
  have e : (p : HField) * h.logCoeff p = coeff p (zlog h.right) - coeff p (zlog h.left) := by
    unfold logCoeff
    rw [mul_div_cancel₀ _ hp']
  have h0 : dh ℓ (p : HField) = 0 := by
    have h1 : ∀ n : ℕ, dh ℓ (n : HField) = 0 := fun n => by
      induction n with
      | zero => rw [Nat.cast_zero, dh_zero]
      | succ n ih => rw [Nat.cast_succ, dh_add, ih, dh_one, add_zero]
    exact h1 p
  have h1 := congrArg (dh ℓ) e
  rw [dh_mul, h0, zero_mul, zero_add, dh_sub, dh_coeff_zlog, dh_coeff_zlog, ← mul_sub] at h1
  exact mul_left_cancel₀ hp' h1

/-- **The marker entry is the derivative of `c_p` in the marker direction** (`eq:log-row` with the
visible zeros). -/
theorem markerDirection_logCoeff (h : Coequal F G N) {D J₀ δ : ℕ} (hD : 0 < D)
    (hp : D + δ ≤ N) (hJ : D + J₀ ≤ N) (vis : ∀ a ≤ N - (D + δ), ent h.xM (D + δ) a = 0) :
    h.markerDirection D J₀ δ (h.logCoeff (D + δ)) = ent h.xM (D + δ) (N - (D + J₀)) := by
  set p := D + δ with hpdef
  set W := wS h.left with hW
  have hW0 : PowerSeries.constantCoeff W ≠ 0 := constantCoeff_wS _
  set M := N - (D + J₀) with hM
  -- the truncated convolution of `W⁻¹` with `W` at a column beyond the visible ones
  have conv : ∀ a, N - p < a → a ≤ M →
      (∑ i ∈ range (δ - J₀ + 1), coeff i W⁻¹ *
        (if i ≤ M - a then coeff (M - a - i) W else 0)) = if a = M then 1 else 0 := by
    intro a ha haM
    have hle : M - a + 1 ≤ δ - J₀ + 1 := by omega
    rw [← sum_subset (range_mono hle) fun i _ hi => by
      rw [mem_range] at hi
      rw [ite_eq_right (by omega), mul_zero]]
    have h1 : (∑ i ∈ range (M - a + 1), coeff i W⁻¹ *
        (if i ≤ M - a then coeff (M - a - i) W else 0)) = coeff (M - a) (W⁻¹ * W) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      rw [ite_eq_left (by omega)]
    rw [h1, PowerSeries.inv_mul_cancel _ hW0, PowerSeries.coeff_one]
    exact if_congr (by omega) rfl rfl
  have row : ∀ i ∈ range (δ - J₀ + 1),
      dh (D + J₀ + i).toPNat' (h.logCoeff p)
        = ∑ a ∈ range (N + 1), ent h.xM p a *
            (if a ≤ M ∧ i ≤ M - a then coeff (M - a - i) W else 0) := by
    intro i hi
    rw [mem_range] at hi
    have hℓ : (((D + J₀ + i).toPNat' : ℕ+) : ℕ) = D + J₀ + i := by
      rw [Nat.toPNat'_coe, ite_eq_left (by omega)]
    have hℓN : D + J₀ + i ≤ N := by omega
    rw [h.dh_logCoeff _ (by omega), h.log_row _ (by rw [hℓ]; exact hℓN) hp, hℓ]
    rw [← sum_subset (range_mono (show N - (D + J₀ + i) + 1 ≤ N + 1 by omega)) fun a _ ha => by
      rw [mem_range] at ha
      rw [ite_eq_right (by omega), mul_zero]]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    rw [ite_eq_left (by omega), show N - (D + J₀ + i) - a = M - a - i by omega]
  unfold markerDirection
  rw [sum_congr rfl fun i hi => by rw [row i hi, mul_sum]]
  rw [sum_comm, sum_eq_single M]
  · by_cases hvis : M ≤ N - p
    · rw [vis M hvis]
      exact sum_eq_zero fun i _ => by rw [zero_mul, mul_zero]
    have := conv M (by omega) le_rfl
    rw [ite_eq_left rfl] at this
    calc (∑ i ∈ range (δ - J₀ + 1), coeff i W⁻¹ * (ent h.xM p M *
            (if M ≤ M ∧ i ≤ M - M then coeff (M - M - i) W else 0)))
        = ent h.xM p M * ∑ i ∈ range (δ - J₀ + 1), coeff i W⁻¹ *
            (if i ≤ M - M then coeff (M - M - i) W else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          simp only [le_refl, true_and]
          ring
      _ = ent h.xM p M := by rw [this, mul_one]
  · intro a _ haM
    by_cases hvis : a ≤ N - p
    · exact sum_eq_zero fun i _ => by rw [vis a hvis, zero_mul, mul_zero]
    by_cases haM' : a ≤ M
    swap
    · exact sum_eq_zero fun i _ => by
        rw [ite_eq_right (fun c => haM' c.1), mul_zero, mul_zero]
    have := conv a (by omega) haM'
    rw [ite_eq_right haM] at this
    calc (∑ i ∈ range (δ - J₀ + 1), coeff i W⁻¹ * (ent h.xM p a *
            (if a ≤ M ∧ i ≤ M - a then coeff (M - a - i) W else 0)))
        = ent h.xM p a * ∑ i ∈ range (δ - J₀ + 1), coeff i W⁻¹ *
            (if i ≤ M - a then coeff (M - a - i) W else 0) := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ => ?_
          simp only [haM', true_and]
          ring
      _ = 0 := by rw [this, mul_zero]
  · intro hn
    exact absurd (mem_range.2 (by omega)) hn

/-- The polynomial case of `eq:lag-polynomial`: `c_{D+δ} = r P` in a domain `A` of letters on
which the marker direction is a derivation, `r = R[D]` being a prime not dividing the positive
multiples of its derivative. -/
structure PolynomialCase (h : Coequal F G N) (D J₀ δ : ℕ) (A : Type*) [CommRing A] [IsDomain A]
    [WfDvdMonoid A] where
  /-- The inclusion into the field of letters. -/
  φ : A →+* HField
  injective : Function.Injective φ
  /-- The marker direction on `A`. -/
  d : A → A
  d_add : ∀ x y, d (x + y) = d x + d y
  d_mul : ∀ x y, d (x * y) = d x * y + x * d y
  φ_d : ∀ x, φ (d x) = h.markerDirection D J₀ δ (φ x)
  /-- The value `R[D]`. -/
  r : A
  /-- The quotient `c_{D+δ} / R[D]`. -/
  P : A
  prime : Prime r
  pivot : ∀ n : ℕ, 0 < n → ¬r ∣ (n : A) * d r
  factor : φ (r * P) = h.logCoeff (D + δ)

/-- **`lem:lag-marker`.** -/
theorem lag_marker (h : Coequal F G N) {D J₀ δ : ℕ} (hD : 0 < D) (hp : D + δ ≤ N)
    (hJ : D + J₀ ≤ N) (vis : ∀ a ≤ N - (D + δ), ent h.xM (D + δ) a = 0)
    (marker : ent h.xM (D + δ) (N - (D + J₀)) = 0)
    {A : Type*} [CommRing A] [IsDomain A] [WfDvdMonoid A] (hc : PolynomialCase h D J₀ δ A) :
    ∀ a ≤ N, ent h.xM (D + δ) a = 0 := by
  have h0 : hc.d (hc.r * hc.P) = 0 := by
    refine hc.injective ?_
    rw [map_zero, hc.φ_d, hc.factor, h.markerDirection_logCoeff hD hp hJ vis, marker]
  have hP := eq_zero_of_derivation_prime_mul hc.d hc.d_mul hc.prime hc.pivot h0
  have hc0 : h.logCoeff (D + δ) = 0 := by
    rw [← hc.factor, hP, mul_zero, map_zero]
  refine (h.row_eq_zero_iff hp (by omega)).2 (sub_eq_zero.1 ?_)
  unfold logCoeff at hc0
  exact (div_eq_zero_iff.1 hc0).resolve_right (Nat.cast_ne_zero.2 (by omega))

end Coequal

end SkewExistenceAyb
