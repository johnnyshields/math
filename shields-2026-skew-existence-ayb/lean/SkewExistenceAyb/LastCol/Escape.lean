/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The moving increment of the leading list

`eq:escape-increment` in `subsec:row-promotion`.  The leading list `B` has period `d`, so it is
read on `ZMod d`.  It is odd about `r`, vanishes on the two blanks, and has no proper period:
`∃ h, B (h + s) ≠ B h` for the shift `s ≠ 0` at hand.
-/

namespace SkewExistenceAyb.LastCol

open Finset

variable {K : Type*} [Field K] [CharZero K] {d e ρ σ : ℕ} {B : ZMod d → K} {r s : ZMod d}

omit [CharZero K] in
/-- The increments of a list on a cycle sum to zero. -/
lemma sum_increment [NeZero d] (B : ZMod d → K) (s : ZMod d) : ∑ h, (B (h + s) - B h) = 0 := by
  rw [sum_sub_distrib, sub_eq_zero]
  exact Equiv.sum_comp (Equiv.addRight s) B

omit [CharZero K] in
/-- Oddness about `r` makes the increment by `s` symmetric under `h ↦ r - s - h`. -/
lemma increment_reflect (odd : ∀ h, B (r - h) = -B h) (s h : ZMod d) :
    B (r - s - h + s) - B (r - s - h) = B (h + s) - B h := by
  rw [show r - s - h + s = r - h by ring, show r - s - h = r - (h + s) by ring, odd, odd]
  ring

/-- **`eq:escape-increment`, long case** (`j > d + e`): some increment off the two residues `r`
and `-s` is nonzero.  The two omitted increments are equal. -/
theorem exists_increment_off_pair [NeZero d] (odd : ∀ h, B (r - h) = -B h)
    (moves : ∃ h, B (h + s) ≠ B h) :
    ∃ h : ZMod d, h ≠ r ∧ h + s ≠ 0 ∧ B h ≠ B (h + s) := by
  by_contra H
  push Not at H
  set f : ZMod d → K := fun h => B (h + s) - B h with hf
  have supp : ∀ h, h ∉ ({r, -s} : Finset (ZMod d)) → f h = 0 := by
    intro h hh
    rw [mem_insert, mem_singleton, not_or] at hh
    have := H h hh.1 fun h0 => hh.2 (eq_neg_of_add_eq_zero_left h0)
    simp [hf, this]
  have pair : f r = f (-s) := by
    have := increment_reflect odd s (-s)
    rwa [show r - s - -s = r by ring] at this
  have total : ∑ h ∈ ({r, -s} : Finset (ZMod d)), f h = 0 := by
    rw [sum_subset (subset_univ _) fun h _ hh => supp h hh]
    exact sum_increment B s
  have hr : f r = 0 := by
    by_cases h : r = -s
    · rwa [h, pair_eq_singleton, sum_singleton, ← h] at total
    · rw [sum_pair h, ← pair, ← two_mul] at total
      exact (mul_eq_zero.1 total).resolve_left two_ne_zero
  have all : ∀ h, f h = 0 := by
    intro h
    by_cases hh : h ∈ ({r, -s} : Finset (ZMod d))
    · rw [mem_insert, mem_singleton] at hh
      rcases hh with rfl | rfl
      · exact hr
      · rw [← pair]
        exact hr
    · exact supp h hh
  obtain ⟨h, hh⟩ := moves
  exact hh (sub_eq_zero.1 (all h))

omit [Field K] [CharZero K] in
/-- A residue in the upper `e` places is one of the low blank `-1, …, -e`. -/
private lemma eq_neg_of_large [NeZero d] (m : ZMod d) (h : d - e ≤ m.val) :
    ∃ k, 1 ≤ k ∧ k ≤ e ∧ m = -(k : ZMod d) := by
  have hm := m.val_lt
  refine ⟨d - m.val, by omega, by omega, ?_⟩
  rw [Nat.cast_sub hm.le, ZMod.natCast_self, ZMod.natCast_zmod_val]
  ring

/-- **`eq:escape-increment`, first source, `ρ ≤ e`**: the blank contains `[-e, ρ]`, and a moving
increment starts at some `h ∈ [1, d - e - 1]`. -/
theorem exists_increment_low_blank (he : e < d) (hρ : ρ ≤ e) (hr : r = (ρ : ZMod d) - e)
    (odd : ∀ h, B (r - h) = -B h)
    (blankLow : ∀ k : ℕ, 1 ≤ k → k ≤ e → B (-(k : ZMod d)) = 0)
    (blankHigh : ∀ k : ℕ, 1 ≤ k → k ≤ e → B (r + k) = 0)
    (moves : ∃ h, B (h + s) ≠ B h) :
    ∃ h : ℕ, 1 ≤ h ∧ h + e < d ∧ (h : ZMod d) + s ≠ 0 ∧ B h ≠ B (h + s) := by
  have : NeZero d := ⟨by omega⟩
  -- the whole interval `[0, ρ]` is blank
  have mid : ∀ m : ℕ, m ≤ ρ → B (m : ZMod d) = 0 := by
    intro m hm
    by_cases h : ρ < m + e
    · have hk := blankHigh (m + e - ρ) (by omega) (by omega)
      rwa [hr, Nat.cast_sub (by omega : ρ ≤ m + e), Nat.cast_add,
        show (ρ : ZMod d) - e + ((m : ZMod d) + e - ρ) = m by ring] at hk
    · obtain rfl : m = 0 := by omega
      have hρe : ρ = e := by omega
      have h0 := odd 0
      rw [hr, hρe, sub_self, sub_zero] at h0
      rw [Nat.cast_zero]
      exact (mul_eq_zero.1 (show (2 : K) * B 0 = 0 by linear_combination h0)).resolve_left
        two_ne_zero
  have range : ∀ m : ZMod d, B m ≠ 0 → 1 ≤ m.val ∧ m.val + e < d := by
    intro m hm
    have hcast := ZMod.natCast_zmod_val m
    refine ⟨?_, ?_⟩
    · by_contra h
      exact hm (hcast ▸ mid m.val (by omega))
    · by_contra h
      obtain ⟨k, hk1, hk2, hk⟩ := eq_neg_of_large (e := e) m (by omega)
      exact hm (hk ▸ blankLow k hk1 hk2)
  have finish : ∀ m : ZMod d, B m ≠ 0 → m + s ≠ 0 → B (m + s) ≠ B m →
      ∃ h : ℕ, 1 ≤ h ∧ h + e < d ∧ (h : ZMod d) + s ≠ 0 ∧ B h ≠ B (h + s) := by
    intro m h0 h1 h2
    refine ⟨m.val, (range m h0).1, (range m h0).2, ?_, ?_⟩ <;> rw [ZMod.natCast_zmod_val]
    exacts [h1, h2.symm]
  -- walking along `s`: a value kept forward, or backward, comes back to the start
  have cycle : ∀ h : ZMod d, h + (d : ℕ) • s = h := by simp
  have start : ∃ h, B h ≠ 0 ∧ B (h + s) ≠ B h := by
    by_contra H
    push Not at H
    obtain ⟨h0, hh0⟩ := moves
    by_cases hz : B h0 = 0
    swap
    · exact hh0 (H h0 hz)
    have hne : B (h0 + s) ≠ 0 := fun h => hh0 (h.trans hz.symm)
    have fwd : ∀ n : ℕ, B (h0 + s + n • s) = B (h0 + s) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [succ_nsmul, ← add_assoc, H _ (ih.symm ▸ hne), ih]
    have := fwd (d - 1)
    rw [add_assoc, ← succ_nsmul', Nat.sub_add_cancel (by omega : 1 ≤ d), cycle] at this
    exact hne (this.symm.trans hz)
  obtain ⟨h1, hB1, hmove⟩ := start
  have enter : ∃ g, B (g + s) = B h1 ∧ B g ≠ B h1 := by
    by_contra H
    push Not at H
    have back : ∀ n : ℕ, B (h1 + n • s) = B h1 → B h1 = B h1 ∧ ∀ m ≤ n, B (h1 + m • s) = B h1 := by
      intro n
      induction n with
      | zero =>
        intro h
        exact ⟨rfl, fun m hm => by rw [Nat.le_zero.1 hm]; exact h⟩
      | succ n ih =>
        intro h
        rw [succ_nsmul, ← add_assoc] at h
        have := H _ h
        refine ⟨rfl, fun m hm => ?_⟩
        rcases hm.lt_or_eq with hm | rfl
        · exact (ih this).2 m (by omega)
        · rw [succ_nsmul, ← add_assoc]
          exact h
    have := (back d (by rw [cycle])).2 1 (by omega)
    rw [one_nsmul] at this
    exact hmove this
  obtain ⟨g, hg1, hg2⟩ := enter
  set h2 := r - s - g with hh2
  have v2 : B h2 = -B h1 := by
    rw [hh2, show r - s - g = r - (g + s) by ring, odd, hg1]
  have v2s : B (h2 + s) = -B g := by
    rw [hh2, show r - s - g + s = r - g by ring, odd]
  have m2 : B (h2 + s) ≠ B h2 := by
    rw [v2, v2s]
    exact fun h => hg2 (neg_injective h)
  have hB2 : B h2 ≠ 0 := by
    rw [v2]
    exact neg_ne_zero.2 hB1
  by_cases h : h1 + s = 0
  swap
  · exact finish h1 hB1 h hmove
  refine finish h2 hB2 (fun h' => ?_) m2
  have : h2 = h1 := by
    rw [eq_neg_of_add_eq_zero_left h', eq_neg_of_add_eq_zero_left h]
  rw [this] at v2
  exact hB1 ((mul_eq_zero.1 (show (2 : K) * B h1 = 0 by linear_combination v2)).resolve_left
    two_ne_zero)

/-- **`eq:escape-increment`, first source, `ρ > e`** with `σ = ρ - e` and `2σ + e < d`: a moving
increment starts at some `h ∈ [1, d - e - 1]`. -/
theorem exists_increment_high_blank (hσ : 0 < σ) (hσd : 2 * σ + e < d)
    (odd : ∀ h : ZMod d, B (σ - h) = -B h)
    (blankLow : ∀ k : ℕ, 1 ≤ k → k ≤ e → B (-(k : ZMod d)) = 0)
    (hs : s ≠ 0) (moves : ∃ h, B (h + s) ≠ B h) :
    ∃ h : ℕ, 1 ≤ h ∧ h + e < d ∧ (h : ZMod d) + s ≠ 0 ∧ B h ≠ B (h + s) := by
  have : NeZero d := ⟨by omega⟩
  by_contra H
  push Not at H
  set f : ZMod d → K := fun m => B (m + s) - B m with hf
  have refl : ∀ m, f (σ - s - m) = f m := fun m => increment_reflect odd s m
  have tested : ∀ h : ℕ, 1 ≤ h → h + e < d → (h : ZMod d) + s ≠ 0 → f h = 0 := by
    intro h h1 h2 h3
    simp [hf, H h h1 h2 h3]
  -- a moving point is `0`, `-s`, or in the low blank
  have supp : ∀ m, f m ≠ 0 → m = 0 ∨ m = -s ∨ ∃ k, 1 ≤ k ∧ k ≤ e ∧ m = -(k : ZMod d) := by
    intro m hm
    by_cases h0 : m = 0
    · exact .inl h0
    by_cases h1 : m + s = 0
    · exact .inr (.inl (eq_neg_of_add_eq_zero_left h1))
    refine .inr (.inr (eq_neg_of_large m ?_))
    by_contra h2
    have hpos : m.val ≠ 0 := fun h => h0 ((ZMod.val_eq_zero m).1 h)
    have := tested m.val (by omega) (by omega) (by rwa [ZMod.natCast_zmod_val])
    rw [ZMod.natCast_zmod_val] at this
    exact hm this
  -- a moving point of the low blank reflects to a nonzero value
  have low : ∀ k : ℕ, 1 ≤ k → k ≤ e → f (-(k : ZMod d)) ≠ 0 →
      (σ : ZMod d) - s + k = 0 ∨ (σ : ZMod d) - s + k = -s := by
    intro k hk1 hk2 hk
    have hB : B (σ - s - -(k : ZMod d)) ≠ 0 := by
      rw [show (σ : ZMod d) - s - -(k : ZMod d) = σ - (-(k : ZMod d) + s) by ring, odd]
      refine neg_ne_zero.2 fun h => hk ?_
      simp only [hf, h, blankLow k hk1 hk2, sub_zero]
    rw [← refl] at hk
    rw [sub_neg_eq_add] at hk hB
    rcases supp _ hk with h | h | ⟨k', hk'1, hk'2, h⟩
    · exact .inl h
    · exact .inr h
    · exact (hB (h ▸ blankLow k' hk'1 hk'2)).elim
  have fs : f (-s) = f σ := by
    have := refl (-s)
    rwa [show (σ : ZMod d) - s - -s = σ by ring, eq_comm] at this
  have total : ∑ m, f m = 0 := sum_increment B s
  have all : ∀ m, f m = 0 := by
    by_cases hc : (σ : ZMod d) + s = 0
    · have hs' : s = -(σ : ZMod d) := eq_neg_of_add_eq_zero_right hc
      have h2σ : f ((2 * σ : ℕ) : ZMod d) = 0 := by
        refine tested _ (by omega) (by omega) ?_
        rw [hs', Nat.cast_mul, Nat.cast_ofNat, show (2 : ZMod d) * σ + -(σ : ZMod d) = σ by ring]
        intro h
        exact hs (by rw [hs', h, neg_zero])
      have f0 : f 0 = 0 := by
        have := refl 0
        rw [sub_zero, hs', sub_neg_eq_add, ← two_mul] at this
        rw [← this]
        simpa using h2σ
      have only : ∀ m, m ≠ -s → f m = 0 := by
        intro m hm
        by_contra hne
        rcases supp m hne with rfl | h | ⟨k, hk1, hk2, rfl⟩
        · exact hne f0
        · exact hm h
        have val : ∀ n : ℕ, 0 < n → n < d → (n : ZMod d) ≠ 0 := by
          intro n h1 h2 h
          rw [ZMod.natCast_eq_zero_iff] at h
          exact absurd (Nat.le_of_dvd h1 h) (by omega)
        rcases low k hk1 hk2 hne with h | h
        · refine val (2 * σ + k) (by omega) (by omega) ?_
          rw [hs'] at h
          push_cast
          linear_combination h
        · refine val (σ + k) (by omega) (by omega) ?_
          push_cast
          linear_combination h
      intro m
      by_cases hm : m = -s
      · subst hm
        rwa [sum_eq_single (-s) (fun m _ hm => only m hm) (fun h => (h (mem_univ _)).elim)]
          at total
      · exact only m hm
    · have fσ : f σ = 0 := by
        refine tested σ (by omega) (by omega) hc
      have fms : f (-s) = 0 := fs.trans fσ
      have only : ∀ m, m ∉ ({0, (σ : ZMod d) - s} : Finset (ZMod d)) → f m = 0 := by
        intro m hm
        rw [mem_insert, mem_singleton, not_or] at hm
        by_contra hne
        rcases supp m hne with h | h | ⟨k, hk1, hk2, rfl⟩
        · exact hm.1 h
        · exact hne (h ▸ fms)
        rcases low k hk1 hk2 hne with h | h
        · exact hm.2 (by linear_combination -h)
        · have : (σ : ZMod d) + k = 0 := by linear_combination h
          rw [← eq_neg_of_add_eq_zero_left this, ← sub_eq_zero] at hm
          have hk0 : (σ : ZMod d) = -(k : ZMod d) := eq_neg_of_add_eq_zero_left this
          have hn : ((σ + k : ℕ) : ZMod d) = 0 := by rw [Nat.cast_add]; exact this
          rw [ZMod.natCast_eq_zero_iff] at hn
          exact absurd (Nat.le_of_dvd (by omega) hn) (by omega)
      have other : f ((σ : ZMod d) - s) = f 0 := by
        have := refl 0
        rwa [sub_zero] at this
      have f0 : f 0 = 0 := by
        rw [← sum_subset (subset_univ _) fun m _ hm => only m hm] at total
        by_cases h : (0 : ZMod d) = σ - s
        · rwa [← h, pair_eq_singleton, sum_singleton] at total
        · rw [sum_pair h, other, ← two_mul] at total
          exact (mul_eq_zero.1 total).resolve_left two_ne_zero
      intro m
      by_cases hm : m ∈ ({0, (σ : ZMod d) - s} : Finset (ZMod d))
      · rw [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl
        exacts [f0, other.trans f0]
      · exact only m hm
  obtain ⟨h, hh⟩ := moves
  exact hh (sub_eq_zero.1 (all h))

/-- The bound `2σ + e < d` used in the case `ρ > e`: from `d + ρ < x`, `x ≤ d + e + δ` and
`δ < d - ρ`. -/
theorem two_shift_add_lt {x δ : ℕ} (hρ : e < ρ) (hx : d + ρ < x) (hxδ : x ≤ d + e + δ)
    (hδ : δ + ρ < d) : 2 * (ρ - e) + e < d := by
  omega

/-- The hypotheses of `exists_increment_high_blank` hold together: `d = 6`, `e = 1`, `σ = 1`,
`B = (0, 0, 0, 1, -1, 0)`. -/
theorem exists_increment_high_blank_nonvacuous :
    ∃ B : ZMod 6 → ℚ, (∀ h, B (((1 : ℕ) : ZMod 6) - h) = -B h) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 1 → B (-(k : ZMod 6)) = 0) ∧
      (∃ h, B (h + 1) ≠ B h) := by
  refine ⟨fun m => if m = 3 then 1 else if m = 4 then -1 else 0, ?_, ?_, ⟨2, ?_⟩⟩
  · intro h
    have h3 : ((1 : ℕ) : ZMod 6) - h = 3 ↔ h = 4 := by revert h; decide
    have h4 : ((1 : ℕ) : ZMod 6) - h = 4 ↔ h = 3 := by revert h; decide
    have h34 : (3 : ZMod 6) ≠ 4 := by decide
    simp only [h3, h4]
    by_cases a : h = 3
    · subst a; simp [h34]
    by_cases b : h = 4
    · subst b; simp [h34.symm]
    simp [a, b]
  · intro k h1 h2
    obtain rfl : k = 1 := by omega
    have h3 : -((1 : ℕ) : ZMod 6) ≠ 3 := by decide
    have h4 : -((1 : ℕ) : ZMod 6) ≠ 4 := by decide
    simp only [h3, h4, ite_false]
  · dsimp only
    rw [ite_eq_left (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    norm_num

/-- The hypotheses of `exists_increment_low_blank` hold together: `d = 6`, `e = 1`, `ρ = 1`,
`r = 0`, `B = (0, 0, 1, 0, -1, 0)`. -/
theorem exists_increment_low_blank_nonvacuous :
    ∃ B : ZMod 6 → ℚ, (∀ h, B (0 - h) = -B h) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 1 → B (-(k : ZMod 6)) = 0) ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ 1 → B (0 + (k : ZMod 6)) = 0) ∧
      (∃ h, B (h + 1) ≠ B h) := by
  refine ⟨fun m => if m = 2 then 1 else if m = 4 then -1 else 0, ?_, ?_, ?_, ⟨1, ?_⟩⟩
  · intro h
    have h2 : (0 : ZMod 6) - h = 2 ↔ h = 4 := by revert h; decide
    have h4 : (0 : ZMod 6) - h = 4 ↔ h = 2 := by revert h; decide
    have h24 : (2 : ZMod 6) ≠ 4 := by decide
    simp only [h2, h4]
    by_cases a : h = 2
    · subst a; simp [h24]
    by_cases b : h = 4
    · subst b; simp [h24.symm]
    simp [a, b]
  · intro k h1 h2
    obtain rfl : k = 1 := by omega
    have h2 : -((1 : ℕ) : ZMod 6) ≠ 2 := by decide
    have h4 : -((1 : ℕ) : ZMod 6) ≠ 4 := by decide
    simp only [h2, h4, ite_false]
  · intro k h1 h2
    obtain rfl : k = 1 := by omega
    have h2 : 0 + ((1 : ℕ) : ZMod 6) ≠ 2 := by decide
    have h4 : 0 + ((1 : ℕ) : ZMod 6) ≠ 4 := by decide
    simp only [h2, h4, ite_false]
  · have h2 : (1 : ZMod 6) + 1 = 2 := by decide
    have h12 : (1 : ZMod 6) ≠ 2 := by decide
    have h14 : (1 : ZMod 6) ≠ 4 := by decide
    simp only [h2, h12, h14, ite_true, ite_false]
    norm_num

end SkewExistenceAyb.LastCol
