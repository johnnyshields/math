/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int

/-!
# Packing of ordered component intervals

Formalizes the length accounting in `shields-2026-skew-restoration-bash.tex`,
“Recognizing a composition on the mate” (`rs:inventory`).  Disjoint closed component
intervals leave a positive gap at each end and between consecutive intervals.  Equality
in this length bound forces every gap to have length one.
-/

open scoped BigOperators

namespace SkewRestorationBash

private theorem sum_component_gaps (a t : ℕ → ℤ) (r : ℕ) :
    ∑ i ∈ Finset.range r, (a (i + 1) - a i - t i) =
      a r - a 0 - ∑ i ∈ Finset.range r, t i := by
  induction r with
  | zero => simp
  | succ r ih =>
    simp only [Finset.sum_range_succ, ih]
    omega

/-- For `r + 1` ordered closed intervals with actual starts `a` and spans `t`, the excess length
beyond the spans is at least `r + 2`: the `r` internal gaps and two end gaps. -/
theorem component_span_slack (a t : ℕ → ℤ) (r : ℕ) (M : ℤ)
    (left : 1 ≤ a 0) (right : 1 ≤ M - a r - t r)
    (separated : ∀ i < r, 1 ≤ a (i + 1) - a i - t i) :
    (r : ℤ) + 2 ≤ M - ∑ i ∈ Finset.range (r + 1), t i := by
  have hsum : (r : ℤ) ≤ ∑ i ∈ Finset.range r, (a (i + 1) - a i - t i) := by
    simpa using (Finset.sum_le_sum (s := Finset.range r)
      (fun i hi => separated i (Finset.mem_range.mp hi)) :
      (∑ _i ∈ Finset.range r, (1 : ℤ)) ≤ ∑ i ∈ Finset.range r, (a (i + 1) - a i - t i))
  rw [sum_component_gaps] at hsum
  rw [Finset.sum_range_succ]
  omega

/-- Equality in the span budget forces both exterior gaps and every interior gap to be one.
The proof uses the lengths of the actual closed intervals, not an ordering of prime labels. -/
theorem component_gaps_eq_one_of_packed (a t : ℕ → ℤ) (r : ℕ) (M : ℤ)
    (left : 1 ≤ a 0) (right : 1 ≤ M - a r - t r)
    (separated : ∀ i < r, 1 ≤ a (i + 1) - a i - t i)
    (packed : M - (∑ i ∈ Finset.range (r + 1), t i) = (r : ℤ) + 2) :
    a 0 = 1 ∧ M - a r - t r = 1 ∧ ∀ i < r, a (i + 1) - a i - t i = 1 := by
  let excess := fun i : ℕ => a (i + 1) - a i - t i - 1
  have nonneg : ∀ i ∈ Finset.range r, 0 ≤ excess i := by
    intro i hi
    exact sub_nonneg.mpr (separated i (Finset.mem_range.mp hi))
  have hsum : ∑ i ∈ Finset.range r, excess i =
      a r - a 0 - (∑ i ∈ Finset.range r, t i) - (r : ℤ) := by
    change (∑ i ∈ Finset.range r, ((a (i + 1) - a i - t i) - 1)) = _
    rw [Finset.sum_sub_distrib, sum_component_gaps]
    simp
  have hzero : ∑ i ∈ Finset.range r, excess i = 0 := by
    have hnonneg := Finset.sum_nonneg nonneg
    rw [Finset.sum_range_succ] at packed
    omega
  have hleft : a 0 = 1 := by
    rw [Finset.sum_range_succ] at packed
    omega
  have hright : M - a r - t r = 1 := by
    rw [Finset.sum_range_succ] at packed
    omega
  refine ⟨hleft, hright, fun i hi => ?_⟩
  have hz := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp hzero i (Finset.mem_range.mpr hi)
  dsimp [excess] at hz
  omega

private theorem mem_component_interval_of_adjacent (a t : ℕ → ℤ) (r : ℕ) (x : ℤ)
    (start : a 0 = 1) (gaps : ∀ i < r, a (i + 1) = a i + t i + 1)
    (lower : 1 ≤ x) (upper : x ≤ a r + t r) :
    ∃ i ≤ r, a i ≤ x ∧ x ≤ a i + t i := by
  induction r with
  | zero =>
    exact ⟨0, le_rfl, start.symm ▸ lower, upper⟩
  | succ r ih =>
    by_cases hx : x ≤ a r + t r
    · obtain ⟨i, hir, hlo, hhi⟩ := ih (fun i hi => gaps i (Nat.lt_succ_of_lt hi)) hx
      exact ⟨i, hir.trans (Nat.le_succ r), hlo, hhi⟩
    · have hgap := gaps r (Nat.lt_succ_self r)
      exact ⟨r + 1, le_rfl, by omega, upper⟩

/-- In a packed source every interior grid lies in an actual closed child interval.
Only the intervals between the heads remain in the packed word comparison
(`rs:inventory`, `rs:packed-intervals`). -/
theorem packed_interior_grid_mem (a t : ℕ → ℤ) (r : ℕ) (M x : ℤ)
    (left : 1 ≤ a 0) (right : 1 ≤ M - a r - t r)
    (separated : ∀ i < r, 1 ≤ a (i + 1) - a i - t i)
    (packed : M - (∑ i ∈ Finset.range (r + 1), t i) = (r : ℤ) + 2)
    (lower : 1 ≤ x) (upper : x < M) :
    ∃ i ≤ r, a i ≤ x ∧ x ≤ a i + t i := by
  obtain ⟨hfirst, hlast, hgaps⟩ := component_gaps_eq_one_of_packed a t r M left right separated
    packed
  refine mem_component_interval_of_adjacent a t r x hfirst (fun i hi => ?_) lower (by omega)
  have := hgaps i hi
  omega

end SkewRestorationBash
