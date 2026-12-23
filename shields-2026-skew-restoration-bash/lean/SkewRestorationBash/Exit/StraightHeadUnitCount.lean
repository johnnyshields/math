/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# Counting the ones of the coarse words

Let `x j`, `y j` (`1 ≤ j ≤ n`) be the two coarse bits of a source whose interior components are
single cells.  At a free grid the bits agree; a cell contributes the pair `(0, 1)` at its first
grid and `(1, 0)` at the next.  Then the number of ones in each word is `r + u`, where `r` is the
number of cells and `u` the number of grids with both bits one
(`a27geometry:free-grid`, `ρ(D) = r + u + 1`).
-/

open Finset

namespace SkewRestorationBash

/-- The pattern of coarse bits of a source with single-cell interior components. -/
def CellBitPattern (n : ℕ) (x y : ℕ → ℕ) : Prop :=
  (∀ j, 1 ≤ j → j ≤ n → x j ≤ 1 ∧ y j ≤ 1) ∧
  ∀ j, 1 ≤ j → j ≤ n →
    x j = y j ∨
    (x j = 0 ∧ y j = 1 ∧ j + 1 ≤ n ∧ x (j + 1) = 1 ∧ y (j + 1) = 0) ∨
    (x j = 1 ∧ y j = 0 ∧ 2 ≤ j ∧ x (j - 1) = 0 ∧ y (j - 1) = 1)

/-- Cells and free ones: the cells are the grids with bits `(0, 1)`, and a cell is followed by
the grid with bits `(1, 0)`. -/
theorem cell_pair_card {n : ℕ} {x y : ℕ → ℕ} (h : CellBitPattern n x y) :
    ((Icc 1 n).filter fun j => x j = 1 ∧ y j = 0).card =
      ((Icc 1 n).filter fun j => x j = 0 ∧ y j = 1).card := by
  symm
  apply Finset.card_bij (fun j _ => j + 1)
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj ⊢
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hj
    rcases h.2 j h1 h2 with e | ⟨_, _, h5, h6, h7⟩ | ⟨e1, e2, _⟩
    · omega
    · exact ⟨⟨by omega, h5⟩, h6, h7⟩
    · omega
  · intro a _ b _ hab
    omega
  · intro b hb
    simp only [mem_filter, mem_Icc] at hb
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hb
    rcases h.2 b h1 h2 with e | ⟨e1, e2, _⟩ | ⟨_, _, h5, h6, h7⟩
    · omega
    · omega
    · refine ⟨b - 1, ?_, by omega⟩
      simp only [mem_filter, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, h6, h7⟩

/-- The number of ones in the first coarse word is `r + u`. -/
theorem ones_x_eq {n : ℕ} {x y : ℕ → ℕ} (h : CellBitPattern n x y) :
    ∑ j ∈ Icc 1 n, x j =
      ((Icc 1 n).filter fun j => x j = 0 ∧ y j = 1).card +
        ((Icc 1 n).filter fun j => x j = 1 ∧ y j = 1).card := by
  have hcard := cell_pair_card h
  have hx : ∑ j ∈ Icc 1 n, x j = ((Icc 1 n).filter fun j => x j = 1).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j hj
    have := (h.1 j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).1
    split_ifs with e <;> omega
  have hy := (h.1)
  have hsplit : ((Icc 1 n).filter fun j => x j = 1).card =
      ((Icc 1 n).filter fun j => x j = 1 ∧ y j = 0).card +
        ((Icc 1 n).filter fun j => x j = 1 ∧ y j = 1).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext j
      simp only [mem_filter, mem_union, mem_Icc]
      constructor
      · rintro ⟨hj, e⟩
        have := (hy j hj.1 hj.2).2
        by_cases e2 : y j = 0
        · exact Or.inl ⟨hj, e, e2⟩
        · exact Or.inr ⟨hj, e, by omega⟩
      · rintro (⟨hj, e, _⟩ | ⟨hj, e, _⟩) <;> exact ⟨hj, e⟩
    · rw [Finset.disjoint_left]
      intro j h1 h2
      simp only [mem_filter] at h1 h2
      omega
  rw [hx, hsplit, hcard, Nat.add_comm]

/-- The number of ones in the second coarse word is also `r + u`. -/
theorem ones_y_eq {n : ℕ} {x y : ℕ → ℕ} (h : CellBitPattern n x y) :
    ∑ j ∈ Icc 1 n, y j =
      ((Icc 1 n).filter fun j => x j = 0 ∧ y j = 1).card +
        ((Icc 1 n).filter fun j => x j = 1 ∧ y j = 1).card := by
  have hy : ∑ j ∈ Icc 1 n, y j = ((Icc 1 n).filter fun j => y j = 1).card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro j hj
    have := (h.1 j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).2
    split_ifs with e <;> omega
  rw [hy, ← Finset.card_union_of_disjoint]
  · congr 1
    ext j
    simp only [mem_filter, mem_union, mem_Icc]
    constructor
    · rintro ⟨hj, e⟩
      have := (h.1 j hj.1 hj.2).1
      by_cases e2 : x j = 0
      · exact Or.inl ⟨hj, e2, e⟩
      · exact Or.inr ⟨hj, by omega, e⟩
    · rintro (⟨hj, _, e⟩ | ⟨hj, _, e⟩) <;> exact ⟨hj, e⟩
  · rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [mem_filter] at h1 h2
    omega
