/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# The number of free grids

For a source with `M` periods and `r` high children, let `a j` be the indicator that a high
child starts at grid `j`.  Different high children have disjoint closed intervals, so
`a j * a (j + 1) = 0`, and the first and last grids start no child.  A grid `j` with
`1 ≤ j < M` is free when neither `a (j - 1)` nor `a j` is one.  The number of free grids is
`M - 2r - 1` (`a27geometry:free-grid`, first count).
-/

open Finset

namespace SkewRestorationBash

/-- The free-grid count: with `r` high children, `e + 2r + 1 = M`. -/
theorem free_grid_count (M : ℕ) (a : ℕ → ℕ) (h01 : ∀ j, a j ≤ 1)
    (hdis : ∀ j, a j * a (j + 1) = 0) (h0 : a 0 = 0) (hl : a (M - 1) = 0) (hM : 1 ≤ M) :
    ((Ico 1 M).filter fun j => a (j - 1) = 0 ∧ a j = 0).card + 2 * ∑ j ∈ range M, a j + 1 = M := by
  classical
  have hpt : ∀ j ∈ Ico 1 M,
      (if a (j - 1) = 0 ∧ a j = 0 then 1 else 0) + a (j - 1) + a j = 1 := by
    intro j hj
    obtain ⟨hj1, _⟩ := Finset.mem_Ico.mp hj
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    have h1 := h01 k
    have h2 := h01 (k + 1)
    have h3 := hdis k
    simp only [Nat.add_sub_cancel]
    rcases (by omega : a k = 0 ∨ a k = 1) with e | e <;>
      rcases (by omega : a (k + 1) = 0 ∨ a (k + 1) = 1) with e' | e' <;>
      simp [e, e'] at h3 ⊢
  have hsum := Finset.sum_congr rfl hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  rw [Finset.card_filter]
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hl
  simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel] at hsum ⊢
  have hr1 := Finset.sum_range_succ a m
  have hr2 := Finset.sum_range_succ' a m
  have e1 : ∑ x ∈ range m, a (1 + x - 1) = ∑ x ∈ range m, a x := by
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    omega
  have e2 : ∑ x ∈ range m, a (1 + x) = ∑ x ∈ range m, a (x + 1) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [Nat.add_comm]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_one] at hsum
  rw [e1, e2] at hsum
  omega
