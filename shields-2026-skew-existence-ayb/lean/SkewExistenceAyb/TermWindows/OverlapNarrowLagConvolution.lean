/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.TermWindows.OverlapNarrowBalance
import Mathlib.RingTheory.PowerSeries.Expand

/-! # The actual grid-supported lag convolution -/

namespace SkewExistenceAyb.TermWindows

open Finset SkewExistenceAyb SkewExistenceAyb.Terminal SkewExistenceAyb.Layers

variable {K : Type*} [Field K]
variable {X Y : ℕ → ℕ → K} {n e H δ d t w s : ℕ} {f : ZMod d → K}

/-- Exact coefficients of the actual common substitution: nonzero shifts have order a multiple
of `w`, and the remaining coefficient is read from the uncompressed binomial power. -/
theorem narrow_power_expanded (θ : K) (w0 : 0 < w) {q b : ℕ} (bq : b ≤ q) :
    powC (shift θ w) q b =
      if w ∣ q - b then PowerSeries.coeff ((q - b) / w)
        ((1 + PowerSeries.C θ * PowerSeries.X) ^ b : PowerSeries K) else 0 := by
  have h : (1 + PowerSeries.C θ * PowerSeries.X ^ w : PowerSeries K) ^ b =
      PowerSeries.expand w w0.ne' ((1 + PowerSeries.C θ * PowerSeries.X) ^ b) := by
    simp [PowerSeries.expand_C]
  rw [powC, shift_eq, mul_pow, PowerSeries.coeff_X_pow_mul', ite_eq_left bq, h,
    PowerSeries.coeff_expand]

/-- The binomial coefficient left by `narrow_power_expanded` is explicit. -/
theorem narrow_binomial_coefficient (θ : K) (b k : ℕ) :
    PowerSeries.coeff k ((1 + PowerSeries.C θ * PowerSeries.X) ^ b : PowerSeries K) =
      (b.choose k : K) * θ ^ k := by
  have rx : PowerSeries.rescale θ (PowerSeries.X : PowerSeries K) =
      PowerSeries.C θ * PowerSeries.X := by
    ext m
    simp
  have h : ((1 + PowerSeries.C θ * PowerSeries.X) ^ b : PowerSeries K) =
      PowerSeries.rescale θ ((1 + PowerSeries.X) ^ b) := by
    rw [map_pow, map_add, map_one, rx]
  have hs : ((1 + PowerSeries.X) ^ b : PowerSeries K) =
      (((1 : Polynomial K) + Polynomial.X) ^ b).toPowerSeries := by
    simp
  rw [h, PowerSeries.coeff_rescale, hs, Polynomial.coeff_coe, Polynomial.coeff_one_add_X_pow]
  ring

/-- Every coefficient of the actual shift power, including all higher orders. -/
theorem narrow_power_binomial (θ : K) (w0 : 0 < w) {q b : ℕ} (bq : b ≤ q) :
    powC (shift θ w) q b =
      if w ∣ q - b then ((b.choose ((q - b) / w) : ℕ) : K) * θ ^ ((q - b) / w)
      else 0 := by
  rw [narrow_power_expanded θ w0 bq]
  split_ifs
  · exact narrow_binomial_coefficient θ b _
  · rfl

/-- Physical lag-row sites which can actually contribute: on the grid, above the true lower
total, and reached by a positive whole number of shift orders. -/
def lagCandidates (n d t w i : ℕ) : Finset ℕ :=
  (range (n - i + 1)).filter (fun b =>
    d ∣ b ∧ b + w ≤ n - i ∧ n ≤ t + b ∧ w ∣ n - i - b)

/-- The finite convolution after expanding the actual common substitution at every order. -/
theorem Band.narrow_lag_binomial_sum (B : Band X Y n e H δ d t f)
    (θ : K) (w0 : 0 < w) {i : ℕ} :
    (∑ b ∈ (range (n - i + 1)).filter (fun b => d ∣ b ∧ b + w ≤ n - i),
      powC (shift θ w) (n - i) b * Y t b) =
    ∑ b ∈ lagCandidates n d t w i,
      ((b.choose ((n - i - b) / w) : ℕ) : K) * θ ^ ((n - i - b) / w) * Y t b := by
  unfold lagCandidates
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun b hb => ?_
  have bq : b ≤ n - i := by have := mem_range.1 hb; omega
  by_cases fit : d ∣ b ∧ b + w ≤ n - i
  swap
  · rcases not_and_or.mp fit with hd | hw
    · simp [hd]
    · simp [hw]
  by_cases live : n ≤ t + b
  swap
  · have low : t + b < n := by omega
    simp [fit, live, B.Y_low t b low]
  by_cases mult : w ∣ n - i - b
  · simp only [fit, live, mult, true_and, ite_true]
    rw [narrow_power_binomial θ w0 bq, ite_eq_left mult]
  · simp only [fit.1, fit.2, live, mult, true_and, and_false, ite_false, ite_true]
    rw [narrow_power_binomial θ w0 bq, ite_eq_right mult, zero_mul]

/-- Every candidate is an actual earlier physical lag-row entry with a full shift order. -/
theorem lag_candidate_facts {i b : ℕ} (hb : b ∈ lagCandidates n d t w i) :
    b ≤ n - i ∧ d ∣ b ∧ b + w ≤ n - i ∧ n ≤ t + b ∧ w ∣ n - i - b := by
  obtain ⟨hr, hd, hw, hl, hm⟩ := mem_filter.1 hb
  exact ⟨by have := mem_range.1 hr; omega, hd, hw, hl, hm⟩

/-- Every contributing shift index satisfies the actual grid congruence and fits before the
leading lag-row total. -/
theorem lag_candidate_index (dn : d ∣ n) {i b : ℕ} (iN : i ≤ n)
    (hb : b ∈ lagCandidates n d t w i) :
    d ∣ i + ((n - i - b) / w) * w ∧
      ((n - i - b) / w) * w ≤ t - i := by
  have facts := lag_candidate_facts hb
  have divEq : (n - i - b) / w * w = n - i - b := Nat.div_mul_cancel facts.2.2.2.2
  constructor
  · have h := Nat.dvd_sub dn facts.2.1
    have eq : n - b = i + (n - i - b) := by omega
    rwa [eq, ← divEq] at h
  · rw [divEq]
    omega

/-- The complete convolution is zero when no positive fitted shift index meets the
grid congruence. This applies at arbitrary lag, without assuming lag-row values vanish. -/
theorem Band.narrow_lag_zero_of_no_fitted_index
    (B : Band X Y n e H δ d t f) (θ : K) (w0 : 0 < w) {i : ℕ} (iN : i ≤ n)
    (none : ∀ k, 0 < k → k * w ≤ t - i → ¬d ∣ i + k * w) :
    (∑ b ∈ (range (n - i + 1)).filter (fun b => d ∣ b ∧ b + w ≤ n - i),
      powC (shift θ w) (n - i) b * Y t b) = 0 := by
  rw [B.narrow_lag_binomial_sum θ w0]
  apply sum_eq_zero
  intro b hb
  have facts := lag_candidate_facts hb
  have idx := lag_candidate_index B.d_n iN hb
  have kpos : 0 < (n - i - b) / w := by
    have divEq : (n - i - b) / w * w = n - i - b := Nat.div_mul_cancel facts.2.2.2.2
    by_contra h
    have kz : (n - i - b) / w = 0 := Nat.eq_zero_of_not_pos h
    rw [kz, zero_mul] at divEq
    omega
  exact False.elim (none _ kpos idx.2 idx.1)

/-- If the grid and shift have a common divisor not dividing the post index, no shift order
can reach an actual grid column, regardless of the lag. -/
theorem Band.narrow_lag_zero_of_gcd
    (B : Band X Y n e H δ d t f) (θ : K) (w0 : 0 < w) {i : ℕ} (iN : i ≤ n)
    (off : ¬Nat.gcd d w ∣ i) :
    (∑ b ∈ (range (n - i + 1)).filter (fun b => d ∣ b ∧ b + w ≤ n - i),
      powC (shift θ w) (n - i) b * Y t b) = 0 := by
  apply B.narrow_lag_zero_of_no_fitted_index θ w0 iN
  intro k _ _ h
  have hsum : Nat.gcd d w ∣ i + k * w := (Nat.gcd_dvd_left d w).trans h
  have hw : Nat.gcd d w ∣ k * w := dvd_mul_of_dvd_right (Nat.gcd_dvd_right d w) k
  have hi := Nat.dvd_sub hsum hw
  rw [Nat.add_sub_cancel] at hi
  exact off hi

/-- This gcd branch preserves the actual first-read physical entry at arbitrary lag. -/
theorem Cycle.narrow_row_unchanged_of_gcd
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (w0 : 0 < w) (wd : w < d) {i : ℕ}
    (i0 : 0 < i) (id : i < d) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u) (off : ¬Nat.gcd d w ∣ i) :
    substXY (shift θ w) Y (t + w) (n - i) = Y (t + w) (n - i) := by
  have h := S.narrow_row_grid_correction θ w0 wd i0 iN tN row sn rowFit ih
  rw [S.band.narrow_lag_grid_cutoff θ i0 id iN,
    S.band.narrow_lag_zero_of_gcd θ w0 iN off, mul_zero, add_zero] at h
  exact h

/-- This arithmetic fit lies beyond the earlier short-lag branch; it is not a witness to the
fitted coefficient equations. -/
theorem long_lag_gcd_branch_fits :
    ∃ (d δ R w e t s N n p L Q i : ℕ),
      d = 18 ∧ δ = 12 ∧ R = d - δ ∧ 2 ≤ δ ∧ 2 * e + δ + 3 ≤ d ∧
      e < R ∧ 2 * R < d ∧ R < w ∧ w + R < d ∧
      d ∣ t ∧ d ∣ n ∧ L ∣ p ∧ p ∣ n - d ∧ t + e < L ∧
      3 * p + d ≤ n ∧ 0 < Q ∧ p ∣ Q ∧ 2 * Q + p ≤ n - d ∧
      i = d - e - 1 ∧ i + s = t + w ∧ 2 * w ≤ t - i ∧
      ¬Nat.gcd d w ∣ i ∧ s + R ≤ N ∧ N ≤ t + e := by
  refine ⟨18, 12, 6, 8, 0, 36, 27, 36, 180, 54, 54, 54, 17, ?_⟩
  norm_num

/-- A candidate's measured contribution, including its actual binomial weight. -/
def lagTerm (Y : ℕ → ℕ → K) (θ : K) (n t w i b : ℕ) : K :=
  ((b.choose ((n - i - b) / w) : ℕ) : K) * θ ^ ((n - i - b) / w) * Y t b

/-- At the first regular read, the first active shift index is at least two.  The theorem
isolates the least index of an actual nonzero weighted source, without claiming one exists. -/
theorem lag_first_active (θ : K) {i : ℕ} (w0 : 0 < w) (sourceoff : ¬d ∣ n - i - w)
    (active : ∃ b ∈ lagCandidates n d t w i, lagTerm Y θ n t w i b ≠ 0) :
    ∃ k b, 2 ≤ k ∧ b ∈ lagCandidates n d t w i ∧
      (n - i - b) / w = k ∧ lagTerm Y θ n t w i b ≠ 0 ∧
      ∀ k' < k, ∀ b' ∈ lagCandidates n d t w i,
        (n - i - b') / w = k' → lagTerm Y θ n t w i b' = 0 := by
  classical
  have existsK : ∃ k, ∃ b ∈ lagCandidates n d t w i,
      (n - i - b) / w = k ∧ lagTerm Y θ n t w i b ≠ 0 := by
    obtain ⟨b, hb, hn⟩ := active
    exact ⟨(n - i - b) / w, b, hb, rfl, hn⟩
  let k := Nat.find existsK
  obtain ⟨b, hb, heq, hn⟩ := Nat.find_spec existsK
  change (n - i - b) / w = k at heq
  have facts := lag_candidate_facts hb
  have divEq : (n - i - b) / w * w = n - i - b := Nat.div_mul_cancel facts.2.2.2.2
  have kg : 2 ≤ k := by
    by_contra h
    have ks : k = 0 ∨ k = 1 := by omega
    rcases ks with hk | hk
    · rw [heq, hk] at divEq
      simp only [zero_mul] at divEq
      omega
    · rw [heq, hk] at divEq
      simp only [one_mul] at divEq
      apply sourceoff
      have eq : b = n - i - w := by omega
      rw [← eq]
      exact facts.2.1
  refine ⟨k, b, kg, hb, heq, hn, ?_⟩
  intro k' hk' b' hb' heq'
  by_contra hn'
  have hmin := Nat.find_min' existsK ⟨b', hb', heq', hn'⟩
  omega

/-- Termwise zero on the actual older lag-row sites is sufficient; no cancellation is
fabricated from the arithmetic fit. -/
theorem lag_binomial_sum_zero_of_sites (θ : K) {i : ℕ}
    (sites : ∀ b ∈ lagCandidates n d t w i, Y t b = 0) :
    (∑ b ∈ lagCandidates n d t w i, lagTerm Y θ n t w i b) = 0 := by
  exact sum_eq_zero fun b hb => by rw [lagTerm, sites b hb, mul_zero]

/-- The exact missing condition for the actual first regular test, now with all shift powers
expanded and the true older support imposed. -/
theorem Cycle.first_read_binomial_obligation [CharZero K]
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (θ0 : θ ≠ 0) (w0 : 0 < w) (wd : w < d)
    {i : ℕ} (i0 : 0 < i) (id : i < d) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u) (old : Y (t + w) (n - i) = 0) :
    substXY (shift θ w) Y (t + w) (n - i) = 0 ↔
      (∑ b ∈ lagCandidates n d t w i, lagTerm Y θ n t w i b) = 0 := by
  rw [S.first_read_residual_obligation θ θ0 w0 wd i0 id iN tN row sn rowFit ih old,
    S.band.narrow_lag_binomial_sum θ w0]
  rfl

/-- With a unique candidate and nonzero binomial weight, the measured equation is exactly one
physical lag-row coefficient, not a cancellation claim. -/
theorem lag_unique_candidate_iff [CharZero K] (θ : K) (θ0 : θ ≠ 0) {i b : ℕ}
    (only : lagCandidates n d t w i = {b}) (weight : (n - i - b) / w ≤ b) :
    (∑ a ∈ lagCandidates n d t w i, lagTerm Y θ n t w i a) = 0 ↔ Y t b = 0 := by
  rw [only, sum_singleton, lagTerm]
  have choose : ((b.choose ((n - i - b) / w) : ℕ) : K) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.choose_pos weight))
  have coef := mul_ne_zero choose (pow_ne_zero ((n - i - b) / w) θ0)
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left coef
  · intro h
    rw [h, mul_zero]

/-- If the leading pivot is the sole candidate, a nontrivial anchor gauge necessarily makes
the first regular post test nonzero. This is conditional on the actual `Cycle` data and the
specified pre-change test; no example satisfying those hypotheses is asserted. -/
theorem Cycle.unique_pivot_changes_test [CharZero K]
    {p L : ℕ} {F : ZMod L → K} (S : Cycle X Y n e H δ d t p L f F)
    (θ : K) (θ0 : θ ≠ 0) (w0 : 0 < w) (wd : w < d)
    {i : ℕ} (i0 : 0 < i) (id : i < d) (iN : i ≤ n) (tN : t ≤ n)
    (row : i + s = t + w) (sn : s < t) (rowFit : t + w ≤ n)
    (ih : ∀ u < s, BandAt Y n d t u) (old : Y (t + w) (n - i) = 0)
    (only : lagCandidates n d t w i = {n - t})
    (weight : (n - i - (n - t)) / w ≤ n - t) :
    substXY (shift θ w) Y (t + w) (n - i) ≠ 0 := by
  intro zero
  have sumzero := (S.first_read_binomial_obligation θ θ0 w0 wd i0 id iN tN row sn rowFit ih old).1 zero
  have lead := (lag_unique_candidate_iff (Y := Y) θ θ0 only weight).1 sumzero
  apply S.pivot
  have value : tabC Y n 0 t = Y (n - t) t := by
    unfold tabC zent
    rw [ite_eq_left (by omega)]
    congr 1
    omega
  rw [value, S.band.Y_skew, lead, neg_zero]

/-- A singleton leading-pivot candidate is arithmetically compatible with the overlap size
constraints; this is not a witness to the fitted coefficient equations. -/
theorem unique_pivot_arithmetic_fit :
    lagCandidates 341 11 55 5 10 = {286} ∧
      (341 - 10 - 286) / 5 = 9 ∧ 9 ≤ 286 ∧
      11 ∣ 55 ∧ 11 ∣ 341 ∧ 110 ∣ 341 - 11 ∧ 3 * 110 + 11 ≤ 341 ∧
      2 * 55 < 110 + 11 ∧ 2 * 110 + 110 ≤ 341 - 11 ∧
      4 < 5 ∧ 5 + 4 < 11 ∧ 10 + 50 = 55 + 5 ∧ 50 + 4 ≤ 55 := by
  constructor
  · decide
  · norm_num

/-- If the measured binomial sum vanishes, each isolated candidate is balanced by the sum of
all the other actual lag-row terms. No pairwise cancellation is assumed. -/
theorem lag_candidate_measured_balance (θ : K) {i b : ℕ}
    (hb : b ∈ lagCandidates n d t w i)
    (balance : (∑ a ∈ lagCandidates n d t w i,
      ((a.choose ((n - i - a) / w) : ℕ) : K) * θ ^ ((n - i - a) / w) * Y t a) = 0) :
    ((b.choose ((n - i - b) / w) : ℕ) : K) * θ ^ ((n - i - b) / w) * Y t b =
      -(∑ a ∈ (lagCandidates n d t w i).erase b,
        ((a.choose ((n - i - a) / w) : ℕ) : K) * θ ^ ((n - i - a) / w) * Y t a) := by
  have h := sum_erase_add (lagCandidates n d t w i)
    (fun a => ((a.choose ((n - i - a) / w) : ℕ) : K) * θ ^ ((n - i - a) / w) * Y t a) hb
  rw [balance] at h
  linear_combination h

/-- If an active lag source exists, the needed measured equation starts at the least actual
nonzero shift index and balances it against the remaining sources. -/
theorem lag_first_measured_equation (θ : K) {i : ℕ} (w0 : 0 < w)
    (sourceoff : ¬d ∣ n - i - w)
    (active : ∃ b ∈ lagCandidates n d t w i, lagTerm Y θ n t w i b ≠ 0)
    (balance : (∑ a ∈ lagCandidates n d t w i, lagTerm Y θ n t w i a) = 0) :
    ∃ k b, 2 ≤ k ∧ b ∈ lagCandidates n d t w i ∧
      (n - i - b) / w = k ∧ lagTerm Y θ n t w i b ≠ 0 ∧
      lagTerm Y θ n t w i b = -(∑ a ∈ (lagCandidates n d t w i).erase b,
        lagTerm Y θ n t w i a) ∧
      ∀ k' < k, ∀ b' ∈ lagCandidates n d t w i,
        (n - i - b') / w = k' → lagTerm Y θ n t w i b' = 0 := by
  obtain ⟨k, b, k2, hb, hk, activeB, minimal⟩ :=
    lag_first_active θ w0 sourceoff active
  refine ⟨k, b, k2, hb, hk, activeB, ?_, minimal⟩
  exact lag_candidate_measured_balance θ hb (by simpa only [lagTerm] using balance)

end SkewExistenceAyb.TermWindows
