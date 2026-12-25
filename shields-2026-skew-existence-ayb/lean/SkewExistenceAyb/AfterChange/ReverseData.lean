/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.TopPure
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-!
# The lists of a later full comparison

Formalizes, from `shields-2026-skew-existence-ayb.tex`, `subsec:reverse-clock`, the lists
`W^r_i = Y'_{N-i,i+r}` and `Z^r_i = X'_{N-i,i-δ+r}`, the coefficient identity on unexcluded
positions, and the inputs of `eq:reverse-horizon` through `eq:reverse-mean` (`ReverseData`), and
proves the exclusion of the regular positions and the vanishing of the mixed placements.
-/

namespace SkewExistenceAyb.AfterChange

open Finset

variable {K : Type*} [Field K] [CharZero K]

/-- An excluded complementary position: `(H mod P) + kP` with `k ≥ 1`. -/
def Excluded (P H i : ℤ) : Prop := P ∣ i - H ∧ P ≤ i

/-- The data of `subsec:reverse-clock`.  `W` is the list of the opposite reading, `Z` that of the
reading with the pulse, `f` the profile of least period `d`, odd about `δ` and zero on `[0, δ]`,
with which `Z 0` agrees on private sites.  `identity` is the coefficient identity at cost `r`
relative to the pulse on unexcluded positions.  `early` collects the rows below the lag and the
rows already cleared, `lag0` the vanishing of the site zero, `period` the fitting `P`-period of
`W^r` obtained from the pre-change measurement, and `test` the two lifts of the leading list
compared in the placements (`v`, `v + P`, or `0`, `P`).  The room in `test` is
enough for the step of `Z` to be read directly, or directly and by reflection. -/
structure ReverseData (N δ d P H : ℤ) (R : ℕ) (W Z : ℕ → ℤ → K) (f : ℤ → K) : Prop where
  d_pos : 0 < d
  P_pos : 0 < P
  d_dvd_P : d ∣ P
  d_dvd_N : d ∣ N
  d_dvd_H : d ∣ H
  δ_nonneg : 0 ≤ δ
  δ_lt : δ < d
  supp : ∀ s i, W s i ≠ 0 → 0 ≤ i ∧ i ≤ N - s
  skewW : ∀ (s : ℕ) i, W s i + W s (N - s - i) = 0
  skewZ : ∀ (u : ℕ) a, Z u a + Z u (N + δ - u - a) = 0
  grid0 : ∀ i, W 0 i ≠ 0 → d ∣ i
  f_periodic : ∀ a b : ℤ, d ∣ a - b → f a = f b
  f_odd : ∀ a, f (δ - a) = -f a
  f_blank : ∀ a, 0 ≤ a → a ≤ δ → f a = 0
  f_least : ∀ s : ℤ, (∀ a, f (a + s) = f a) → d ∣ s
  z0 : ∀ a, (¬d ∣ a ∨ 0 < δ) → Z 0 a = f a
  identity : ∀ r : ℕ, 0 < r → r ≤ R → ∀ i j k : ℤ, i + j + k = N + δ - r →
    0 ≤ i → i ≤ N → 0 ≤ j → j ≤ N → 0 ≤ k → k ≤ N →
    ¬Excluded P H i → ¬Excluded P H j → ¬Excluded P H k →
    ∑ s ∈ range (r + 1), (W s i * (Z (r - s) j + Z (r - s) k)
      + W s j * (Z (r - s) i + Z (r - s) k)
      + W s k * (Z (r - s) i + Z (r - s) j)) = 0
  early : ∀ r : ℕ, 0 < r → r ≤ R → ∀ i, i < d → ¬d ∣ i → ¬d ∣ i + r → W r i = 0
  lag0 : ∀ r : ℕ, 0 < r → r ≤ R → W r 0 = 0
  period : ∀ r : ℕ, 0 < r → r ≤ R → ∀ a, 0 ≤ a → a + P ≤ N - r →
    (P ∣ H + r → ¬P ∣ a - H) → W r (a + P) = W r a
  test : ∃ i0, 0 ≤ i0 ∧ d ∣ i0 ∧ ¬P ∣ i0 - H ∧
    (i0 + 2 * P + 2 * R ≤ N ∨ 2 * P + 2 * R ≤ N ∧ 2 * i0 + P + R ≤ N + 1) ∧
    W 0 (i0 + P) ≠ 0 ∧ (W 0 i0 = W 0 (i0 + P) ∨ (i0 = 0 ∧ W 0 0 = 0))

/-- **The conclusion of `subsec:reverse-clock` through `eq:reverse-horizon`**: at the grades
`0 < r ≤ R` both indices of `W^r` are multiples of `d`. -/
def ReverseSupport (d : ℤ) (R : ℕ) (W : ℕ → ℤ → K) : Prop :=
  ∀ r : ℕ, 0 < r → r ≤ R → ∀ i, W r i ≠ 0 → d ∣ i ∧ d ∣ (r : ℤ)

namespace ReverseData

variable {N δ d P H : ℤ} {R : ℕ} {W Z : ℕ → ℤ → K} {f : ℤ → K}

omit [CharZero K] in
/-- A position off `d` is not excluded. -/
theorem not_excluded (D : ReverseData N δ d P H R W Z f) {a : ℤ} (ha : ¬d ∣ a) :
    ¬Excluded P H a := by
  rintro ⟨h, -⟩
  refine ha ?_
  simpa using (D.d_dvd_P.trans h).add D.d_dvd_H

omit [CharZero K] in
theorem f_zero (D : ReverseData N δ d P H R W Z f) : f 0 = 0 :=
  D.f_blank 0 le_rfl D.δ_nonneg

omit [CharZero K] in
theorem f_delta (D : ReverseData N δ d P H R W Z f) : f δ = 0 :=
  D.f_blank δ D.δ_nonneg le_rfl

omit [CharZero K] in
/-- The level-count witness: for `d ∤ i` there is `δ < j < d` with `f j ≠ 0`, `f j ≠ f (j - i)`
and `j - i` off `δ`. -/
theorem witness [CharZero K] (D : ReverseData N δ d P H R W Z f) {i : ℤ} (hi : ¬d ∣ i) :
    ∃ j, δ < j ∧ j < d ∧ f j ≠ 0 ∧ f j ≠ f (j - i) ∧ ¬d ∣ j - i - δ := by
  have hd := D.d_pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d := ⟨d.toNat, by omega⟩
  obtain ⟨h, hh⟩ : ∃ h : ℕ, (h : ℤ) = δ := ⟨δ.toNat, by have := D.δ_nonneg; omega⟩
  have : NeZero n := ⟨by omega⟩
  set G : ZMod n → K := fun z => f z.val with hG'
  have hG : ∀ a : ℤ, G a = f a := fun a => by
    refine D.f_periodic _ _ ?_
    rw [ZMod.val_intCast, ← hn]
    exact ⟨-(a / n), by rw [Int.emod_def]; ring⟩
  have hodd : ∀ z, G ((h : ZMod n) - z) = -G z := fun z => by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    rw [show (h : ZMod n) - (a : ZMod n) = ((δ - a : ℤ) : ZMod n) by rw [← hh]; push_cast; ring,
      hG, hG, D.f_odd]
  have hzero : ∀ k ≤ h, G (k : ZMod n) = 0 := fun k hk => by
    rw [← Int.cast_natCast, hG]
    exact D.f_blank _ (by omega) (by omega)
  have hleast : ∀ s, (∀ b, G (b + s) = G b) → s = 0 := fun s hs => by
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective s
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, hn]
    refine D.f_least a fun b => ?_
    have := hs b
    rwa [← Int.cast_add, hG, hG] at this
  have hi' : (i : ZMod n) ≠ 0 := by
    rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, hn]
  obtain ⟨z, hz1, hj3, hj4, hj5⟩ := exists_witness G hodd hzero hleast hi'
  obtain ⟨j, hj1, hj2, rfl⟩ : ∃ j : ℕ, h < j ∧ j < n ∧ (j : ZMod n) = z :=
    ⟨z.val, hz1, z.val_lt, ZMod.natCast_zmod_val z⟩
  have e : (j : ZMod n) - (i : ZMod n) = (((j : ℤ) - i : ℤ) : ZMod n) := by push_cast; ring
  rw [e] at hj4 hj5
  rw [← Int.cast_natCast, hG] at hj3 hj4
  rw [hG] at hj4
  refine ⟨j, by omega, by omega, hj3, hj4, fun c => hj5 ?_⟩
  rw [← Int.cast_natCast h, ZMod.intCast_eq_intCast_iff_dvd_sub, hn, hh,
    show δ - ((j : ℤ) - i) = -((j : ℤ) - i - δ) by ring]
  exact dvd_neg.2 c

/-- **The regular positions are zero.**  If the earlier grades are supported on `d` in the
position, then `W^r` vanishes at every `i` with `d ∤ i` and `d ∤ i + r`. -/
theorem regular_zero (D : ReverseData N δ d P H R W Z f) {r : ℕ} (hr0 : 0 < r) (hrR : r ≤ R)
    (ih : ∀ s, s < r → ∀ i, W s i ≠ 0 → d ∣ i) :
    ∀ i, ¬d ∣ i → ¬d ∣ i + r → W r i = 0 := by
  have hd := D.d_pos
  have hδ0 := D.δ_nonneg
  have hδd := D.δ_lt
  suffices h : ∀ n : ℕ, ¬d ∣ (n : ℤ) → ¬d ∣ (n : ℤ) + r → W r n = 0 by
    intro i h1 h2
    by_contra hne
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (D.supp r i hne).1
    exact hne (h n h1 h2)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro h1 h2
    by_contra hne
    have hsupp := D.supp r n hne
    have hnd : d ≤ (n : ℤ) := by
      by_contra h
      exact hne (D.early r hr0 hrR n (by omega) h1 h2)
    obtain ⟨j, hjδ, hjd, hfj, hfji, hji⟩ := D.witness h1
    set i : ℤ := (n : ℤ) with hi
    set a : ℤ := N - r - i with ha
    set k : ℤ := i + δ - j with hk
    have hda : ¬d ∣ a := fun c => h2 (by
      have := D.d_dvd_N.sub c
      rwa [show N - a = i + r by omega] at this)
    have hdj : ¬d ∣ j := fun c => by
      have := Int.le_of_dvd (by omega) c
      omega
    have hdk : ¬d ∣ k := fun c => hji (by
      rw [show j - i - δ = -k by omega]
      exact dvd_neg.2 c)
    -- the two smaller positions
    have small : ∀ b : ℤ, 0 ≤ b → b < i → ¬d ∣ b → ∀ c : ℤ, a + b + c = N + δ - r →
        W r b * (Z 0 a + Z 0 c) = 0 := by
      intro b hb0 hbi hdb c hsum
      by_cases hbr : d ∣ b + r
      swap
      · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb0
        rw [IH m (by omega) hdb hbr, zero_mul]
      refine mul_eq_zero_of_right _ ?_
      have hdc : d ∣ c - (δ - a) := by
        have := D.d_dvd_N.sub hbr
        rwa [show N - (b + r) = c - (δ - a) by omega] at this
      have hdc' : ¬d ∣ c ∨ 0 < δ := by
        rcases eq_or_lt_of_le hδ0 with h0 | h0
        swap
        · exact Or.inr h0
        refine Or.inl fun h => hda ?_
        have := h.sub hdc
        rw [← h0, zero_sub, sub_neg_eq_add, show c - (c + a) = -a by ring] at this
        exact dvd_neg.1 this
      rw [D.z0 a (Or.inl hda), D.z0 c hdc',
        D.f_periodic c (δ - a) hdc, D.f_odd]
      ring
    have e1 := small j (by omega) (by omega) hdj k (by omega)
    have e2 := small k (by omega) (by omega) hdk j (by omega)
    have I := D.identity r hr0 hrR a j k (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (D.not_excluded hda) (D.not_excluded hdj) (D.not_excluded hdk)
    have mid : ∀ s ∈ range (r + 1), s ≠ r → s ≠ 0 →
        W s a * (Z (r - s) j + Z (r - s) k) + W s j * (Z (r - s) a + Z (r - s) k)
          + W s k * (Z (r - s) a + Z (r - s) j) = 0 := by
      intro s hs hsr _
      have hsr' : s < r := by have := mem_range.1 hs; omega
      have z : ∀ b, ¬d ∣ b → W s b = 0 := fun b hb => by
        by_contra h; exact hb (ih s hsr' b h)
      rw [z a hda, z j hdj, z k hdk]; ring
    have z0 : ∀ b, ¬d ∣ b → W 0 b = 0 := fun b hb => by
      by_contra h; exact hb (D.grid0 b h)
    rw [sum_eq_single r (fun s hs hsr => ?_) (fun h => absurd (self_mem_range_succ r) h),
      Nat.sub_self] at I
    swap
    · by_cases hs0 : s = 0
      · subst hs0; rw [z0 a hda, z0 j hdj, z0 k hdk]; ring
      · exact mid s hs hsr hs0
    rw [e1, e2, add_zero, add_zero] at I
    have hWa : W r a = -W r i := by
      have := D.skewW r i
      rw [show N - (r : ℤ) - i = a by omega] at this
      linear_combination this
    have hfk : f k = -f (j - i) := by
      rw [show k = δ - (j - i) by omega, D.f_odd]
    rw [D.z0 j (Or.inl hdj), D.z0 k (Or.inl hdk), hWa, hfk, neg_mul, neg_eq_zero] at I
    rcases mul_eq_zero.1 I with h | h
    · exact hne h
    · exact hfji (by linear_combination h)

end ReverseData

end SkewExistenceAyb.AfterChange
