/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Intervals/Reflection.lean (hop-history model for the chronological departure colors)
import SkewParityWord.Intervals.Hops

/-!
# The half-turn on slot sets

Formalizes the slot-level half-turn of «Finite histories and interval ideals» (`sec:intervals`):
reflection `s ↦ 2 N + 1 - s` of the slots `0, …, 2 N + 1` followed by taking the complement.  It
fixes the initial slot set, turns a hop `s → s + 1` into the hop of the reflected hole from
`2 N - s` to `2 N + 1 - s` of the same letter, and therefore preserves the number of histories
with any given chronological word.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N : ℕ}

/-- Reflection `s ↦ 2 N + 1 - s` of `[0, 2 N + 1]` followed by complement. -/
def halfTurnState (N : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range (2 * N + 2)).filter fun t ↦ 2 * N + 1 - t ∉ S

theorem mem_halfTurnState {S : Finset ℕ} {t : ℕ} :
    t ∈ halfTurnState N S ↔ t < 2 * N + 2 ∧ 2 * N + 1 - t ∉ S := by
  simp [halfTurnState]

theorem halfTurnState_subset (S : Finset ℕ) : halfTurnState N S ⊆ range (2 * N + 2) :=
  filter_subset _ _

theorem halfTurnState_ground (N : ℕ) : halfTurnState N (ground N) = ground N := by
  ext t
  rw [mem_halfTurnState]
  unfold ground
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases ht : t % 2 = 0
    · exact ⟨t / 2, by omega, by omega⟩
    · exfalso
      apply h2
      exact ⟨(2 * N + 1 - t) / 2, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨by omega, ?_⟩
    rintro ⟨j, hj, hj2⟩
    omega

theorem halfTurnState_halfTurnState {S : Finset ℕ} (hS : S ⊆ range (2 * N + 2)) :
    halfTurnState N (halfTurnState N S) = S := by
  ext t
  rw [mem_halfTurnState, mem_halfTurnState]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra ht
    apply h2
    refine ⟨by omega, ?_⟩
    have : 2 * N + 1 - (2 * N + 1 - t) = t := by omega
    rw [this]; exact ht
  · intro ht
    have := mem_range.1 (hS ht)
    refine ⟨this, ?_⟩
    rintro ⟨_, h2⟩
    apply h2
    have : 2 * N + 1 - (2 * N + 1 - t) = t := by omega
    rw [this]; exact ht

theorem movable_halfTurnState {S : Finset ℕ} {s : ℕ} (hs : s ≤ 2 * N) :
    s ∈ movable S ↔ 2 * N - s ∈ movable (halfTurnState N S) := by
  unfold movable
  simp only [mem_filter, mem_halfTurnState]
  have e1 : 2 * N + 1 - (2 * N - s) = s + 1 := by omega
  have e2 : 2 * N + 1 - (2 * N - s + 1) = s := by omega
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨by omega, h2⟩, fun h ↦ h.2 h1⟩
  · rintro ⟨⟨_, h2⟩, h3⟩
    refine ⟨?_, h2⟩
    by_contra h
    exact h3 ⟨by omega, h⟩

theorem halfTurnState_hop {S : Finset ℕ} {s : ℕ} (hs : s ≤ 2 * N) :
    halfTurnState N (hop S s) = hop (halfTurnState N S) (2 * N - s) := by
  ext t
  simp only [hop, mem_halfTurnState, mem_insert, mem_erase]
  constructor
  · rintro ⟨ht, hn⟩
    by_cases h : 2 * N + 1 - t = s
    · left; omega
    · right
      refine ⟨?_, ht, ?_⟩
      · intro h'
        exact hn (Or.inl (by omega))
      · intro hS
        exact hn (Or.inr ⟨h, hS⟩)
  · rintro (h | ⟨h1, h2, h3⟩)
    · refine ⟨by omega, ?_⟩
      rintro (h' | ⟨h', _⟩) <;> omega
    · refine ⟨h2, ?_⟩
      rintro (h' | ⟨_, hm⟩)
      · exact h1 (by omega)
      · exact h3 hm

theorem letterOf_two_mul_sub {s : ℕ} (hs : s ≤ 2 * N) : letterOf (2 * N - s) = letterOf s := by
  unfold letterOf
  have : (2 * N - s) % 2 = s % 2 := by omega
  rw [this]

theorem hop_subset {S : Finset ℕ} {s : ℕ} (hS : S ⊆ range (2 * N + 2)) (hs : s ≤ 2 * N) :
    hop S s ⊆ range (2 * N + 2) := by
  intro x hx
  simp only [hop, mem_insert, mem_erase] at hx
  rcases hx with rfl | ⟨_, hx⟩
  · rw [mem_range]; omega
  · exact hS hx

theorem histCount_cons_le (c : Letter) (w : List Letter) {S T : Finset ℕ}
    (hS : S ⊆ range (2 * N + 2)) (hT : T ⊆ range (2 * N + 2)) :
    histCount (c :: w) S T =
      ∑ s ∈ ((movable S).filter fun s ↦ letterOf s = c).filter (· ≤ 2 * N),
        histCount w (hop S s) T := by
  simp only [histCount]
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ≤ 2 * N)]
  have : ∑ s ∈ ((movable S).filter fun s ↦ letterOf s = c).filter (fun s ↦ ¬ s ≤ 2 * N),
      histCount w (hop S s) T = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    simp only [mem_filter] at hs
    have hsS : s ∈ S := (mem_filter.1 hs.1.1).1
    have := mem_range.1 (hS hsS)
    apply histCount_eq_zero_of_exists_ge w _ _ (2 * N + 2)
    · intro y hy; exact mem_range.1 (hT hy)
    · exact ⟨s + 1, by simp [hop], by omega⟩
  rw [this, add_zero]

/-- The half-turn of slot sets preserves the number of histories with any word. -/
theorem histCount_halfTurnState (w : List Letter) {S T : Finset ℕ}
    (hS : S ⊆ range (2 * N + 2)) (hT : T ⊆ range (2 * N + 2)) :
    histCount w S T = histCount w (halfTurnState N S) (halfTurnState N T) := by
  induction w generalizing S T with
  | nil =>
    simp only [histCount]
    have : S = T ↔ halfTurnState N S = halfTurnState N T := by
      constructor
      · rintro rfl; rfl
      · intro h
        rw [← halfTurnState_halfTurnState hS, h, halfTurnState_halfTurnState hT]
    simp only [this]
  | cons c w ih =>
    rw [histCount_cons_le c w hS hT,
      histCount_cons_le c w (halfTurnState_subset S) (halfTurnState_subset T)]
    apply Finset.sum_nbij' (fun s ↦ 2 * N - s) (fun s ↦ 2 * N - s)
    · intro s hs
      simp only [mem_filter] at hs ⊢
      refine ⟨⟨(movable_halfTurnState hs.2).1 hs.1.1, ?_⟩, by omega⟩
      rw [letterOf_two_mul_sub hs.2]; exact hs.1.2
    · intro t ht
      simp only [mem_filter] at ht ⊢
      have hm := ht.1.1
      have : 2 * N - (2 * N - t) = t := by omega
      refine ⟨⟨?_, ?_⟩, by omega⟩
      · rw [movable_halfTurnState (S := S) (by omega : 2 * N - t ≤ 2 * N), this]
        exact hm
      · rw [letterOf_two_mul_sub (N := N) ht.2]
        exact ht.1.2
    · intro s hs
      simp only [mem_filter] at hs
      omega
    · intro t ht
      simp only [mem_filter] at ht
      omega
    · intro s hs
      simp only [mem_filter] at hs
      obtain ⟨⟨hm, _⟩, hs2⟩ := hs
      rw [ih (hop_subset hS hs2) hT, halfTurnState_hop hs2]

end SkewParityWord
