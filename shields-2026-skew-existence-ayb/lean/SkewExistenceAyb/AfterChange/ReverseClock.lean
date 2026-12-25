/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.AfterChange.ReverseData
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Support of the opposite list through the reverse horizon

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:reverse-clock`: the class moved by the
profile, the `P`-step of `Z^r` from the placements, the average of `eq:reverse-mean`, and the
support of `W^r` on `d` in both indices for `0 < r ≤ R`.  The inputs are the fields of
`ReverseData`; the physical post and cap comparison that follows is not part of this module.
-/

namespace SkewExistenceAyb.AfterChange

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- A window of length `n` may be translated by `m` if the list repeats over the first `m`
positions. -/
theorem sum_range_shift {M : Type*} [AddCommGroup M] (g : ℕ → M) (n m : ℕ)
    (h : ∀ l < m, g (l + n) = g l) : ∑ l ∈ range n, g (l + m) = ∑ l ∈ range n, g l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← ih fun l hl => h l (by omega)]
    rw [← sub_eq_zero, ← sum_sub_distrib]
    have := sum_range_sub (fun l => g (l + m)) n
    simp only [show ∀ l, l + (m + 1) = l + 1 + m from fun l => by omega]
    rw [this, zero_add, sub_eq_zero, Nat.add_comm n m]
    exact h m (by omega)

namespace ReverseData

variable {N δ d P H : ℤ} {R : ℕ} {W Z : ℕ → ℤ → K} {f : ℤ → K}

/-- **The moved class**: for `d ∤ r` there is a private class `c` with a private mate
`δ - r - c` and `f c ≠ f (c + r)`, by the two equal omitted increments. -/
theorem moved_class (D : ReverseData N δ d P H R W Z f) {r : ℤ} (hr : ¬d ∣ r) :
    ∃ c : ℤ, 0 ≤ c ∧ c < d ∧ ¬d ∣ c ∧ ¬d ∣ δ - r - c ∧ f c ≠ f (c + r) := by
  by_contra hcon
  have hd := D.d_pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d := ⟨d.toNat, by omega⟩
  set g : ℤ → K := fun a => f (a + r) - f a with hg
  have gper : ∀ a b : ℤ, d ∣ a - b → g a = g b := fun a b h => by
    simp only [hg]
    rw [D.f_periodic a b h, D.f_periodic (a + r) (b + r) (by rwa [add_sub_add_right_eq_sub])]
  have gsym : ∀ a, g (δ - r - a) = g a := fun a => by
    simp only [hg]
    rw [show δ - r - a + r = δ - a by ring, show δ - r - a = δ - (a + r) by ring, D.f_odd,
      D.f_odd]
    ring
  have hsum : ∑ l ∈ range n, g l = 0 := by
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = r % d :=
      ⟨(r % d).toNat, by have := Int.emod_nonneg r hd.ne'; omega⟩
    have h1 : ∀ l : ℕ, g l = f ((l + m : ℕ) : ℤ) - f (l : ℤ) := fun l => by
      simp only [hg]
      rw [D.f_periodic (l + r) ((l + m : ℕ) : ℤ) ?_]
      push_cast
      rw [hm, add_sub_add_left_eq_sub]
      exact ⟨r / d, by rw [Int.emod_def]; ring⟩
    simp only [h1, sum_sub_distrib, sub_eq_zero]
    refine sum_range_shift (fun l : ℕ => f l) n m fun l _ => D.f_periodic _ _ ?_
    push_cast
    rw [add_sub_cancel_left, hn]
  set e := (δ - r) % d with he
  have he0 : 0 ≤ e := Int.emod_nonneg _ hd.ne'
  have hed : e < d := Int.emod_lt_of_pos _ hd
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = e := ⟨e.toNat, by omega⟩
  have dvd_e : d ∣ δ - r - e := ⟨(δ - r) / d, by rw [he, Int.emod_def]; ring⟩
  have off : ∀ l : ℕ, l < n → l ≠ 0 → l ≠ m → g l = 0 := by
    intro l hl hl0 hlm
    simp only [hg, sub_eq_zero]
    by_contra h
    refine hcon ⟨l, by omega, by omega, fun c => ?_, fun c => ?_, Ne.symm h⟩
    · have := Int.le_of_dvd (by omega) c
      omega
    · have h2 : d ∣ (l : ℤ) - e := by
        have := dvd_e.sub c
        rwa [show δ - r - e - (δ - r - l) = (l : ℤ) - e by ring] at this
      have h3 := Int.eq_zero_of_abs_lt_dvd h2 (abs_lt.2 ⟨by omega, by omega⟩)
      omega
  have hgm : g m = g 0 := by
    rw [hm, ← gsym 0, sub_zero]
    exact gper _ _ (by rw [← neg_sub]; exact dvd_neg.2 dvd_e)
  have g0 : g 0 = 0 := by
    have n0 : 0 < n := by omega
    by_cases hm0 : m = 0
    · rw [sum_eq_single 0 (fun l hl hl0 => off l (mem_range.1 hl) hl0 (hm0 ▸ hl0))
        (fun h => absurd (mem_range.2 n0) h)] at hsum
      simpa using hsum
    · rw [← sum_subset (s₁ := {0, m}) (fun l hl => ?_) (fun l hl hl' => ?_),
        sum_pair (Ne.symm hm0), Nat.cast_zero, hgm, ← two_mul] at hsum
      · exact (mul_eq_zero.1 hsum).resolve_left two_ne_zero
      · rw [mem_insert, mem_singleton] at hl
        exact mem_range.2 (by omega)
      · rw [mem_insert, mem_singleton, not_or] at hl'
        exact off l (mem_range.1 hl) hl'.1 hl'.2
  have gzero : ∀ a, g a = 0 := by
    intro a
    have ha0 := Int.emod_nonneg a hd.ne'
    have had := Int.emod_lt_of_pos a hd
    have ha : d ∣ a - a % d := ⟨a / d, by rw [Int.emod_def]; ring⟩
    rw [gper a _ ha]
    obtain ⟨l, hl⟩ : ∃ l : ℕ, (l : ℤ) = a % d := ⟨(a % d).toNat, by omega⟩
    rw [← hl]
    by_cases hl0 : l = 0
    · rw [hl0]; exact g0
    by_cases hlm : l = m
    · rw [hlm, hgm, g0]
    exact off l (by omega) hl0 hlm
  exact hr (D.f_least r fun a => sub_eq_zero.1 (gzero a))

/-- **The mixed equation** at a position `i` of the grid and a private start `j` in a class with a
private mate: the three placements reduce to the differences of `Z` on the leg `i`. -/
theorem mixed (D : ReverseData N δ d P H R W Z f) {r : ℕ} (hr0 : 0 < r) (hrR : r ≤ R)
    (ih : ∀ s, s < r → ∀ i, W s i ≠ 0 → d ∣ i)
    {c : ℤ} (hc : ¬d ∣ c) (hc' : ¬d ∣ δ - r - c) {i j : ℤ} (hi : d ∣ i)
    (hix : ¬Excluded P H i) (hj : d ∣ j - c) (hi0 : 0 ≤ i) (hiN : i ≤ N) (hj0 : 0 ≤ j)
    (hjN : j ≤ N) (hk0 : 0 ≤ N + δ - r - i - j) (hkN : N + δ - r - i - j ≤ N) :
    ∑ s ∈ range (r + 1), W s i * (Z (r - s) j - Z (r - s) (i + j + s)) = 0 := by
  have hd := D.d_pos
  have hδ0 := D.δ_nonneg
  have hδd := D.δ_lt
  set k : ℤ := N + δ - r - i - j with hk
  have hdj : ¬d ∣ j := fun h => hc (by
    have := h.sub hj
    rwa [sub_sub_cancel] at this)
  have hdk : ¬d ∣ k := fun h => hc' (by
    have := (h.sub D.d_dvd_N).add (hi.add hj)
    rwa [show k - N + (i + (j - c)) = δ - r - c by omega] at this)
  have I := D.identity r hr0 hrR i j k (by omega) hi0 hiN hj0 hjN hk0 hkN hix
    (D.not_excluded hdj) (D.not_excluded hdk)
  -- a private current leg carries no placement
  have cur : ∀ a b : ℤ, ¬d ∣ a → ¬d ∣ b → i + a + b = N + δ - r →
      W r a * (Z 0 i + Z 0 b) = 0 := by
    intro a b ha hb hs
    by_cases hbr : d ∣ a + r
    swap
    · rw [D.regular_zero hr0 hrR ih a ha hbr, zero_mul]
    refine mul_eq_zero_of_right _ ?_
    have hdb : d ∣ b - δ := by
      have := (D.d_dvd_N.sub hi).sub hbr
      rwa [show N - i - (a + r) = b - δ by omega] at this
    have hδ : 0 < δ := by
      rcases eq_or_lt_of_le hδ0 with h0 | h0
      · rw [← h0, sub_zero] at hdb
        exact absurd hdb hb
      · exact h0
    rw [D.z0 i (Or.inr hδ), D.z0 b (Or.inr hδ), D.f_periodic i 0 (by rwa [sub_zero]),
      D.f_periodic b δ hdb, D.f_zero, D.f_delta, add_zero]
  refine Eq.trans (sum_congr rfl fun s hs => ?_) I
  have hsr : s ≤ r := by have := mem_range.1 hs; omega
  have hj' : W s j * (Z (r - s) i + Z (r - s) k) = 0 := by
    rcases eq_or_lt_of_le hsr with rfl | h
    · rw [Nat.sub_self]
      exact cur j k hdj hdk (by omega)
    · refine mul_eq_zero_of_left ?_ _
      by_contra h'
      exact hdj (ih s h j h')
  have hk' : W s k * (Z (r - s) i + Z (r - s) j) = 0 := by
    rcases eq_or_lt_of_le hsr with rfl | h
    · rw [Nat.sub_self]
      exact cur k j hdk hdj (by omega)
    · refine mul_eq_zero_of_left ?_ _
      by_contra h'
      exact hdk (ih s h k h')
  have hZ : Z (r - s) k = -Z (r - s) (i + j + s) := by
    have := D.skewZ (r - s) k
    rw [show N + δ - ((r - s : ℕ) : ℤ) - k = i + j + s by omega] at this
    linear_combination this
  rw [hj', hk', hZ]
  ring

/-- The `P`-step of `Z` on a private class as far as the placements at the leading lift `i0`
reach, at every grade congruent to `r` modulo `d`. -/
theorem Z_step_direct (D : ReverseData N δ d P H R W Z f) {r : ℕ} (hrR : r ≤ R)
    (ih : ∀ s, 0 < s → s < r → ∀ i, W s i ≠ 0 → d ∣ i ∧ d ∣ (s : ℤ))
    {c : ℤ} (hc : ¬d ∣ c) (hc' : ¬d ∣ δ - r - c) (hf : f c ≠ f (c + r))
    {i0 : ℤ} (hi00 : 0 ≤ i0) (hdi0 : d ∣ i0) (hPi0 : ¬P ∣ i0 - H) (hroom : i0 + P + R ≤ N)
    (hW1 : W 0 (i0 + P) ≠ 0) (hW : W 0 i0 = W 0 (i0 + P) ∨ (i0 = 0 ∧ W 0 0 = 0)) :
    ∀ t : ℕ, 0 < t → t ≤ r → d ∣ (t : ℤ) - r →
      ∀ j, d ∣ j - c → 0 ≤ j → j + P ≤ N → j ≤ N + δ - t - i0 - P →
        Z t (j + P) = Z t j := by
  have hd := D.d_pos
  have hP := D.P_pos
  have hδd := D.δ_lt
  have hδ0 := D.δ_nonneg
  have hdP : d ≤ P := Int.le_of_dvd hP D.d_dvd_P
  set i1 := i0 + P with hi1
  have hdi1 : d ∣ i1 := hdi0.add D.d_dvd_P
  have x0 : ¬Excluded P H i0 := fun h => hPi0 h.1
  have x1 : ¬Excluded P H i1 := fun h => hPi0 (by
    have := h.1.sub (dvd_refl P)
    rwa [show i1 - H - P = i0 - H by omega] at this)
  have ih' : ∀ s, s < r → ∀ i, W s i ≠ 0 → d ∣ i := by
    intro s hs i h
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · exact D.grid0 i h
    · exact (ih s h0 hs i h).1
  have Wper : ∀ s : ℕ, 0 < s → s ≤ R → W s i1 = W s i0 := fun s hs0 hsR =>
    D.period s hs0 hsR i0 hi00 (by omega) fun _ => hPi0
  intro t
  induction t using Nat.strong_induction_on with
  | _ t IH =>
    intro ht0 htr htd j hj hj0 hjN hjR
    have htR : t ≤ R := htr.trans hrR
    have hct : ¬d ∣ δ - t - c := fun h => hc' (by
      have := h.add htd
      rwa [show δ - t - c + ((t : ℤ) - r) = δ - r - c by ring] at this)
    have htr' : ¬d ∣ (t : ℤ) := fun h => by
      refine hf (D.f_periodic _ _ ?_)
      rw [show c - (c + r) = -(r : ℤ) by ring, dvd_neg]
      have := h.sub htd
      rwa [sub_sub_cancel] at this
    have hjP : d ∣ j + P - c := by
      have := hj.add D.d_dvd_P
      rwa [show j - c + P = j + P - c by ring] at this
    have hdj : ¬d ∣ j := fun h => hc (by
      have := h.sub hj
      rwa [sub_sub_cancel] at this)
    have E1 := D.mixed ht0 htR (fun s hs => ih' s (by omega)) hc hct hdi1 x1 hj
      (by omega) (by omega) hj0 (by omega) (by omega) (by omega)
    have E2 := D.mixed ht0 htR (fun s hs => ih' s (by omega)) hc hct hdi0 x0 hjP
      hi00 (by omega) (by omega) (by omega) (by omega) (by omega)
    -- the two equations differ only at grade zero
    have key : ∑ s ∈ range (t + 1), (W s i1 * (Z (t - s) j - Z (t - s) (i1 + j + s))
          - W s i0 * (Z (t - s) (j + P) - Z (t - s) (i0 + (j + P) + s)))
        = W 0 i1 * (Z t j - Z t (i1 + j)) - W 0 i0 * (Z t (j + P) - Z t (i1 + j)) := by
      rw [sum_eq_single 0 (fun s hs hs0 => ?_) (fun h => absurd (mem_range.2 (by omega)) h)]
      · simp only [Nat.sub_zero, Nat.cast_zero, add_zero,
          show i0 + (j + P) = i1 + j by omega]
      have hst : s ≤ t := by have := mem_range.1 hs; omega
      have hs' : 0 < s := Nat.pos_of_ne_zero hs0
      rw [Wper s hs' (hst.trans htR), show i0 + (j + P) + (s : ℤ) = i1 + j + s by omega,
        ← mul_sub, sub_sub_sub_cancel_right]
      by_cases h0 : W s i0 = 0
      · rw [h0, zero_mul]
      refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
      rcases eq_or_lt_of_le hst with rfl | hlt
      · have hdjP : ¬d ∣ j + P := fun h => hdj (by
          have := h.sub D.d_dvd_P
          rwa [add_sub_cancel_right] at this)
        rw [Nat.sub_self, D.z0 j (Or.inl hdj), D.z0 (j + P) (Or.inl hdjP)]
        exact D.f_periodic _ _ (by
          rw [show j - (j + P) = -P by ring]; exact dvd_neg.2 D.d_dvd_P)
      have hds : d ∣ (s : ℤ) := (ih s hs' (by omega) i0 h0).2
      refine (IH (t - s) (by omega) (by omega) (by omega) ?_ j hj hj0 (by omega) (by omega)).symm
      have := htd.sub hds
      rwa [show (t : ℤ) - r - s = ((t - s : ℕ) : ℤ) - r by omega] at this
    rw [sum_sub_distrib, E1, E2, sub_zero] at key
    rcases hW with h | ⟨h0, hz⟩
    · rw [h] at key
      have : W 0 i1 * (Z t (j + P) - Z t j) = 0 := by linear_combination key
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hW1)
    · rw [show W 0 i0 = 0 by rw [h0]; exact hz, zero_mul, sub_zero,
        show i1 + j = j + P by omega] at key
      exact (sub_eq_zero.1 ((mul_eq_zero.1 key.symm).resolve_left hW1)).symm

/-- **The `P`-step of `Z`** on the chosen private class, at every grade congruent to `r` modulo
`d`: directly, and past the reach of the placements by reflection to the mate class. -/
theorem Z_step (D : ReverseData N δ d P H R W Z f) {r : ℕ} (hrR : r ≤ R)
    (ih : ∀ s, 0 < s → s < r → ∀ i, W s i ≠ 0 → d ∣ i ∧ d ∣ (s : ℤ))
    {c : ℤ} (hc : ¬d ∣ c) (hc' : ¬d ∣ δ - r - c) (hf : f c ≠ f (c + r)) :
    ∀ t : ℕ, 0 < t → t ≤ r → d ∣ (t : ℤ) - r →
      ∀ j, d ∣ j - c → 0 ≤ j → j ≤ P + R → Z t (j + P) = Z t j := by
  have hP := D.P_pos
  have hδ0 := D.δ_nonneg
  obtain ⟨i0, hi00, hdi0, hPi0, hroom, hW1, hW⟩ := D.test
  have room : i0 + P + R ≤ N := by omega
  intro t ht0 htr htd j hj hj0 hjR
  by_cases hdir : j ≤ N + δ - t - i0 - P
  · exact D.Z_step_direct hrR ih hc hc' hf hi00 hdi0 hPi0 room hW1 hW t ht0 htr htd j hj hj0
      (by omega) hdir
  have mate : d ∣ (N + δ - t - P - j) - (δ - r - c) := by
    have := ((D.d_dvd_N.sub htd).sub D.d_dvd_P).sub hj
    rwa [show N - ((t : ℤ) - r) - P - (j - c) = (N + δ - t - P - j) - (δ - r - c) by ring] at this
  have m1 : ¬d ∣ δ - r - c := hc'
  have m2 : ¬d ∣ δ - r - (δ - r - c) := by rwa [sub_sub_cancel]
  have m3 : f (δ - r - c) ≠ f (δ - r - c + r) := by
    rw [show δ - (r : ℤ) - c = δ - (c + r) by ring, show δ - (c + r) + (r : ℤ) = δ - c by ring,
      D.f_odd, D.f_odd]
    exact fun e => hf (neg_injective e).symm
  have back := D.Z_step_direct hrR ih m1 m2 m3 hi00 hdi0 hPi0 room hW1 hW t ht0 htr htd
    (N + δ - t - P - j) mate (by omega) (by omega) (by omega)
  have e1 := D.skewZ t j
  have e2 := D.skewZ t (j + P)
  rw [show N + δ - (t : ℤ) - j = N + δ - t - P - j + P by ring] at e1
  rw [show N + δ - (t : ℤ) - (j + P) = N + δ - t - P - j by ring] at e2
  linear_combination e2 - e1 + back

/-- **A whole layer vanishes** at a grade `d ∤ r`, `r ≤ R`, when the earlier grades are supported
on `d` in both indices: the average of `eq:reverse-mean` over a moved class, then the fitting
`P`-period and skewness. -/
theorem layer_zero (D : ReverseData N δ d P H R W Z f) {r : ℕ} (hr0 : 0 < r) (hrR : r ≤ R)
    (hr : ¬d ∣ (r : ℤ))
    (ih : ∀ s, 0 < s → s < r → ∀ i, W s i ≠ 0 → d ∣ i ∧ d ∣ (s : ℤ)) :
    ∀ i, W r i = 0 := by
  have hd := D.d_pos
  have hP := D.P_pos
  have hδd := D.δ_lt
  have hδ0 := D.δ_nonneg
  have hdP : d ≤ P := Int.le_of_dvd hP D.d_dvd_P
  have ih' : ∀ s, s < r → ∀ i, W s i ≠ 0 → d ∣ i := by
    intro s hs i h
    rcases Nat.eq_zero_or_pos s with rfl | h0
    · exact D.grid0 i h
    · exact (ih s h0 hs i h).1
  obtain ⟨c, hc0, hcd, hc, hc', hf⟩ := D.moved_class hr
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) * d = P := by
    obtain ⟨q, hq⟩ := D.d_dvd_P
    have : 0 < q := pos_of_mul_pos_right (hq ▸ hP) hd.le
    exact ⟨q.toNat, by rw [Int.toNat_of_nonneg this.le, hq, mul_comm]⟩
  have n0 : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hn; omega
  obtain ⟨i0, hi00, -, -, hroom, -, -⟩ := D.test
  have room : 2 * P + 2 * R ≤ N := by omega
  -- the positions of the grid below `P`
  have low : ∀ i, d ∣ i → 0 < i → i < P → W r i = 0 := by
    intro i hdi hi0 hiP
    have hjc : ∀ l : ℕ, d ∣ (c + l * d) - c := fun l => by
      rw [add_sub_cancel_left]; exact dvd_mul_left _ _
    have E : ∀ l ∈ range n, ∑ s ∈ range (r + 1),
        W s i * (Z (r - s) (c + l * d) - Z (r - s) (i + (c + l * d) + s)) = 0 := by
      intro l hl
      have hl' : ((l : ℤ) + 1) * d ≤ P := by
        rw [← hn]
        exact mul_le_mul_of_nonneg_right (by have := mem_range.1 hl; omega) hd.le
      have hld : 0 ≤ (l : ℤ) * d := mul_nonneg (Int.natCast_nonneg _) hd.le
      rw [add_mul, one_mul] at hl'
      have hdi' : d ≤ i := Int.le_of_dvd hi0 hdi
      exact D.mixed hr0 hrR ih' hc hc' hdi (fun h => by have := h.2; omega) (hjc l) hi0.le
        (by omega) (by omega) (by omega) (by omega) (by omega)
    have S := sum_eq_zero E
    rw [sum_comm, sum_eq_single r (fun s hs hsr => ?_)
      (fun h => absurd (self_mem_range_succ r) h)] at S
    swap
    · have hsr' : s < r := by have := mem_range.1 hs; omega
      rw [← mul_sum]
      by_cases h0 : W s i = 0
      · rw [h0, zero_mul]
      refine mul_eq_zero_of_right _ ?_
      have hds : d ∣ (s : ℤ) := by
        rcases Nat.eq_zero_or_pos s with rfl | h
        · exact dvd_zero d
        · exact (ih s h hsr' i h0).2
      obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) * d = i + s := by
        obtain ⟨q, hq⟩ := hdi.add hds
        have : 0 ≤ q := (pos_of_mul_pos_right (show 0 < d * q by omega) hd.le).le
        exact ⟨q.toNat, by rw [Int.toNat_of_nonneg this, hq, mul_comm]⟩
      rw [sum_sub_distrib, sub_eq_zero]
      have e : ∀ l : ℕ, i + (c + l * d) + s = c + ((l + m : ℕ) : ℤ) * d := fun l => by
        push_cast; rw [add_mul, hm]; ring
      simp only [e]
      refine (sum_range_shift (fun l : ℕ => Z (r - s) (c + l * d)) n m fun l hl => ?_).symm
      have hlm : ((l : ℤ) + 1) * d ≤ i + s := by
        rw [← hm]
        exact mul_le_mul_of_nonneg_right (by omega) hd.le
      have hld : 0 ≤ (l : ℤ) * d := mul_nonneg (Int.natCast_nonneg _) hd.le
      rw [add_mul, one_mul] at hlm
      have hdi' : d ≤ i := Int.le_of_dvd hi0 hdi
      have h2 : d ∣ ((r - s : ℕ) : ℤ) - r := by
        rw [show ((r - s : ℕ) : ℤ) - r = -(s : ℤ) by omega]
        exact dvd_neg.2 hds
      have := D.Z_step hrR ih hc hc' hf (r - s) (by omega) (by omega) h2 (c + l * d) (hjc l)
        (by omega) (by omega)
      rw [← this]
      congr 1
      push_cast; rw [add_mul, hn]; ring
    have e : ∀ l : ℕ, Z (r - r) (c + l * d) - Z (r - r) (i + (c + l * d) + r)
        = f c - f (c + r) := fun l => by
      have h1 : ¬d ∣ c + l * d := fun h => hc (by
        have := h.sub (hjc l)
        rwa [sub_sub_cancel] at this)
      have h2 : d ∣ (i + (c + l * d) + r) - (c + r) := by
        rw [show (i + (c + l * d) + r) - (c + r) = i + l * d by ring]
        exact hdi.add (dvd_mul_left _ _)
      have h3 : ¬d ∣ i + (c + l * d) + r ∨ 0 < δ := by
        rcases eq_or_lt_of_le hδ0 with h0 | h0
        swap
        · exact Or.inr h0
        refine Or.inl fun h => hc' ?_
        have h4 := h.sub h2
        rw [sub_sub_cancel] at h4
        rw [← h0, zero_sub, show -(r : ℤ) - c = -(c + r) by ring]
        exact dvd_neg.2 h4
      rw [Nat.sub_self, D.z0 _ (Or.inl h1), D.z0 _ h3, D.f_periodic _ c (hjc l),
        D.f_periodic _ _ h2]
    simp only [e] at S
    rw [← mul_sum, sum_const, card_range, nsmul_eq_mul] at S
    have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
    exact (mul_eq_zero.1 S).resolve_right (mul_ne_zero hn0 (sub_ne_zero.2 hf))
  -- every position of the grid
  have grid : ∀ i, d ∣ i → W r i = 0 := by
    intro i hdi
    by_contra hne
    have hs := D.supp r i hne
    have hm0 := Int.emod_nonneg i hP.ne'
    have hmP := Int.emod_lt_of_pos i hP
    have hq : 0 ≤ i / P := Int.ediv_nonneg hs.1 hP.le
    have hdm : d ∣ i % P := by
      rw [Int.emod_def]
      exact hdi.sub (D.d_dvd_P.mul_right _)
    have base : W r (i % P) = 0 := by
      rcases eq_or_lt_of_le hm0 with h | h
      · rw [← h]; exact D.lag0 r hr0 hrR
      · exact low _ hdm h hmP
    have nox : ¬P ∣ H + r := fun h => hr (by
      have := (D.d_dvd_P.trans h).sub D.d_dvd_H
      rwa [add_sub_cancel_left] at this)
    have step : ∀ m : ℕ, i % P + m * P ≤ i → W r (i % P + m * P) = 0 := by
      intro m
      induction m with
      | zero => simpa using fun _ => base
      | succ m ihm =>
        intro h
        have e : i % P + ((m + 1 : ℕ) : ℤ) * P = i % P + m * P + P := by push_cast; ring
        rw [e] at h ⊢
        have : 0 ≤ (m : ℤ) * P := mul_nonneg (Int.natCast_nonneg _) hP.le
        rw [D.period r hr0 hrR _ (by omega) (by omega) fun h => absurd h nox]
        exact ihm (by omega)
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = i / P := ⟨(i / P).toNat, by omega⟩
    have e : i % P + m * P = i := by rw [hm, Int.emod_def]; ring
    exact hne (e ▸ step m e.le)
  intro i
  by_cases h1 : d ∣ i
  · exact grid i h1
  by_cases h2 : d ∣ i + r
  swap
  · exact D.regular_zero hr0 hrR ih' i h1 h2
  have h3 : d ∣ N - r - i := by
    have := D.d_dvd_N.sub h2
    rwa [show N - (i + r) = N - r - i by ring] at this
  have := D.skewW r i
  rwa [grid _ h3, add_zero] at this

/-- **The support through the reverse horizon** (`subsec:reverse-clock`). -/
theorem support (D : ReverseData N δ d P H R W Z f) : ReverseSupport d R W := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r IH =>
    intro hr0 hrR i hne
    have ih : ∀ s, 0 < s → s < r → ∀ i, W s i ≠ 0 → d ∣ i ∧ d ∣ (s : ℤ) :=
      fun s h0 hs => IH s hs h0 (by omega)
    by_cases hr : d ∣ (r : ℤ)
    swap
    · exact absurd (D.layer_zero hr0 hrR hr ih i) hne
    refine ⟨?_, hr⟩
    by_contra hi
    refine hne (D.regular_zero hr0 hrR (fun s hs i h => ?_) i hi fun h => hi ?_)
    · rcases Nat.eq_zero_or_pos s with rfl | h0
      · exact D.grid0 i h
      · exact (ih s h0 hs i h).1
    · have := h.sub hr
      rwa [add_sub_cancel_right] at this

/-- At the grades `0 < r < d` within the horizon the whole layer vanishes. -/
theorem layer_zero_of_lt (D : ReverseData N δ d P H R W Z f) {r : ℕ} (hr0 : 0 < r)
    (hrR : r ≤ R) (hrd : (r : ℤ) < d) (i : ℤ) : W r i = 0 := by
  by_contra hne
  have := Int.le_of_dvd (by omega) (D.support r hr0 hrR i hne).2
  omega

end ReverseData

end SkewExistenceAyb.AfterChange
