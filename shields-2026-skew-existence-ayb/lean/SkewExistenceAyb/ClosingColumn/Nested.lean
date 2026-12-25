/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingColumn.Order
import SkewExistenceAyb.Slab.UpperChain

/-!
# The nonzero rows from `eq:nested-intervals`

`NestedRows` from the confinement of the differences of the placements `b` apart: at the grid `b`
every nonzero difference of reach above `c mod d` lies on an interval `[x, x + c mod D']`.  The
column difference `c_y` is the difference of reach `c - y` at a position of class `y`; at reach at
most `c mod d` the row is placed by the direct support on `d`.
-/

namespace SkewExistenceAyb.ClosingColumn

open Finset SkewExistenceAyb.Slab SkewExistenceAyb.LastColumn SkewExistenceAyb.Columns

variable {K : Type*} [Field K] (C : ColumnData)

/-- A nonzero row of the form `A_{t_j}` is `A_z` at the last step `z` dividing it. -/
lemma rowAt_of_site {y j : ℕ} (hj : j ≤ C.k + 1) (hy0 : 0 < y) (hyc : y ≤ C.c)
    (h : y = C.site (C.t j)) : ∃ i, RowAt C i y := by
  classical
  set s := (range (C.k + 2)).filter fun i => C.t i ∣ y with hs
  have hjs : j ∈ s := mem_filter.2 ⟨mem_range.2 (by omega), h ▸ C.site_dvd _⟩
  set i := s.max' ⟨j, hjs⟩ with hi
  obtain ⟨hir, hiy⟩ := mem_filter.1 (s.max'_mem ⟨j, hjs⟩)
  rw [← hi] at hir hiy
  have hji : j ≤ i := s.le_max' j hjs
  have hik : i ≤ C.k := by
    have := mem_range.1 hir
    by_contra hne
    have he : i = C.k + 1 := by omega
    rw [he, C.t_last] at hiy
    have := Nat.le_of_dvd hy0 hiy
    have := C.c_lt
    omega
  refine ⟨i, hik, ?_, fun hd => ?_⟩
  · have hdvd : C.t j ∣ C.t i := C.t_dvd hji (by omega)
    have h1 : C.c % C.t i % C.t j = C.c % C.t j := Nat.mod_mod_of_dvd _ hdvd
    have hlt : C.c % C.t j < C.t j := Nat.mod_lt _ (C.t_pos hj)
    -- `c = y + c % t j` with `t i ∣ y` and `c % t j < t i`
    have hc : C.c = y + C.c % C.t j := by
      have := Nat.mod_le C.c (C.t j)
      simp only [ColumnData.site, ColumnData.rem] at h
      omega
    have hle : C.t j ≤ C.t i := Nat.le_of_dvd (C.t_pos (by omega)) hdvd
    have h2 : C.c % C.t i = C.c % C.t j := by
      conv_lhs => rw [hc]
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hiy, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (lt_of_lt_of_le hlt hle)]
    simp only [ColumnData.site, ColumnData.rem]
    omega
  · have : i + 1 ∈ s := mem_filter.2 ⟨mem_range.2 (by omega), hd⟩
    have := s.le_max' _ this
    omega

variable {C} {M : ℕ}

/-- **`NestedRows` from `eq:nested-intervals`.**  `confined` is the conclusion of
`upper_chain_confined` at the grid `b`; `sources` says every grid is one of the `t_j`; `read`
reads a nonzero `c_y` as a nonzero difference of reach `c - y` at a position of class `y`;
`support` is the direct visible support on `d`. -/
theorem nestedRows_of_confined {F : ℕ → ZMod C.b → K} {Δ : ℕ → ZMod M → K} {w : ℕ → K}
    (hbM : C.b ∣ M)
    (confined : ∀ T x, C.c % C.d < T → Δ T x ≠ 0 →
      (∃ (D' : ℕ) (h : D' ∣ C.b), Grid C.c C.d F D' ∧ D' ∣ C.b ∧ T = C.c % D' ∧
        res h hbM x = 0) ∨
      (C.c % C.b < T ∧ ∃ h : C.b ∣ C.b, res h hbM x = 0 ∧ (T : ZMod C.b) = C.c))
    (sources : ∀ D', Grid C.c C.d F D' → ∃ j ≤ C.k + 1, C.t j = D')
    (read : ∀ y ∈ activeRows C.c w, ∃ x, Δ (C.c - y) x ≠ 0 ∧
      ∀ (D' : ℕ) (h : D' ∣ C.b), res h hbM x = 0 → D' ∣ y)
    (support : ∀ y ∈ activeRows C.c w, C.d ∣ y) :
    NestedRows C w := by
  intro y hy
  obtain ⟨⟨hy0, hyc⟩, -⟩ := mem_activeRows.1 hy
  by_cases hT : C.c % C.d < C.c - y
  swap
  · refine rowAt_of_site C (j := 0) (by omega) hy0 hyc ?_
    obtain ⟨m, hm⟩ := support y hy
    have h1 : (C.c - y) % C.d = C.c % C.d := by
      have hc : C.c = (C.c - y) + C.d * m := by omega
      conv_rhs => rw [hc]
      rw [Nat.add_mul_mod_self_left]
    have h2 := Nat.mod_le (C.c - y) C.d
    simp only [ColumnData.site, ColumnData.rem, C.t_zero]
    omega
  obtain ⟨x, hx, hxy⟩ := read y hy
  rcases confined _ x hT hx with ⟨D', h, hg, -, hTD, hres⟩ | ⟨hlt, -⟩
  · obtain ⟨j, hj, rfl⟩ := sources D' hg
    refine rowAt_of_site C hj hy0 hyc ?_
    simp only [ColumnData.site, ColumnData.rem]
    omega
  · rw [Nat.mod_eq_of_lt C.c_lt] at hlt
    omega

end SkewExistenceAyb.ClosingColumn
