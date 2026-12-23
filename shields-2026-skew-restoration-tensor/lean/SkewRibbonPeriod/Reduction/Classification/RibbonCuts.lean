-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/RibbonCuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/RibbonCuts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/RibbonCuts.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Classification.RibbonRows
import SkewClassInflation.WordPrefixCuts

/-!
# Proper cuts of a composition and the rows of its ribbon

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal ...").

`mem_properCuts_iff_take`: a proper cut of a composition is a proper prefix sum of its blocks.
`ribbon_sameRow_iff`: contents `k` and `k + 1` of the ribbon of a composition of weight `M`
lie in one row exactly when `M - 1 - k` is not a proper cut.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

theorem mem_prefixEnds_iff (u : List ℕ) (x : ℕ) :
    x ∈ prefixEnds u ↔ ∃ i, 0 < i ∧ i ≤ u.length ∧ x = (u.take i).sum := by
  induction u generalizing x with
  | nil => simp [prefixEnds]
  | cons a u ih =>
    simp only [prefixEnds, Finset.mem_insert, Finset.mem_image, ih, List.length_cons]
    constructor
    · rintro (rfl | ⟨y, ⟨i, hi0, hi, rfl⟩, rfl⟩)
      · exact ⟨1, by omega, by omega, by simp⟩
      · exact ⟨i + 1, by omega, by omega, by simp⟩
    · rintro ⟨i, hi0, hi, rfl⟩
      cases i with
      | zero => omega
      | succ i =>
        by_cases h0 : i = 0
        · subst h0
          left
          simp
        · right
          exact ⟨_, ⟨i, by omega, by omega, rfl⟩, by simp⟩

theorem mem_properCuts_iff_take {M : ℕ} (α : Composition M) (hM : 0 < M) (x : ℕ) :
    x ∈ properCuts α ↔ ∃ j, 0 < j ∧ j < α.blocks.length ∧ x = (α.blocks.take j).sum := by
  have hne : α.blocks ≠ [] := by
    intro e
    have := α.blocks_sum
    rw [e] at this
    simp at this
    omega
  obtain ⟨u, b, he⟩ := List.eq_nil_or_concat α.blocks |>.resolve_left hne
  have he : α.blocks = u ++ [b] := by simpa [List.concat_eq_append] using he
  rw [properCuts_blocks_append_single α u b he, mem_prefixEnds_iff]
  simp only [he, List.length_append, List.length_singleton]
  constructor
  · rintro ⟨i, h0, h1, rfl⟩
    exact ⟨i, h0, by omega, by rw [List.take_append_of_le_length h1]⟩
  · rintro ⟨i, h0, h1, rfl⟩
    exact ⟨i, h0, by omega, by rw [List.take_append_of_le_length (by omega)]⟩

theorem sum_take_mono (l : List ℕ) {i j : ℕ} (h : i ≤ j) :
    (l.take i).sum ≤ (l.take j).sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.sum_append]
  omega

theorem exists_between_of_not_cut (l : List ℕ) (x : ℕ) (hx0 : 0 < x) (hx : x < l.sum)
    (hc : ¬ ∃ j, 0 < j ∧ j < l.length ∧ x = (l.take j).sum) :
    ∃ i, i < l.length ∧ (l.take i).sum < x ∧ x < (l.take (i + 1)).sum := by
  classical
  have hP : (l.take 0).sum < x := by simpa using hx0
  set i := Nat.findGreatest (fun j => (l.take j).sum < x) l.length with hi
  have h1 : (l.take i).sum < x := Nat.findGreatest_spec (P := fun j => (l.take j).sum < x)
    (Nat.zero_le _) hP
  have h2 : i ≤ l.length := Nat.findGreatest_le _
  have h3 : i ≠ l.length := by
    intro e
    rw [e, List.take_length] at h1
    omega
  have hlt : i < l.length := by omega
  refine ⟨i, hlt, h1, ?_⟩
  have h4 : ¬ (l.take (i + 1)).sum < x := Nat.findGreatest_is_greatest (P := fun j => (l.take j).sum < x) (n := l.length) (k := i + 1) (by omega) (by omega)
  by_contra h5
  have h6 : (l.take (i + 1)).sum = x := by omega
  exact hc ⟨i + 1, by omega, by
    by_contra h7
    have h8 : i + 1 = l.length := by omega
    rw [h8, List.take_length] at h6
    omega, h6.symm⟩

theorem ribbon_sameRow_iff {M : ℕ} (α : Composition M) (hM : 0 < M) (k : ℕ) (hk : k + 1 < M) :
    (∃ a : ℤ, (a, a + k) ∈ ribbonCells α hM ∧ (a, a + k + 1) ∈ ribbonCells α hM) ↔
      M - 1 - k ∉ properCuts α := by
  rw [mem_properCuts_iff_take α hM]
  have hs := α.blocks_sum
  have hT : ∀ i, (α.blocks.take i).sum + (α.blocks.drop i).sum = M := by
    intro i
    rw [← List.sum_append, List.take_append_drop, hs]
  constructor
  · rintro ⟨a, h1, h2⟩ ⟨j, hj0, hjl, hx⟩
    rw [mem_ribbonCells] at h1 h2
    obtain ⟨i, hi, rfl, hlo, hhi⟩ := h1
    obtain ⟨i', hi', hai, hlo', hhi'⟩ := h2
    have : i' = i := by exact_mod_cast hai.symm
    rw [this] at hlo' hhi'
    have e1 := hT i
    have e2 := hT (i + 1)
    simp only [add_sub_cancel_left] at hlo hhi hlo' hhi'
    by_cases hji : j ≤ i
    · have := sum_take_mono α.blocks hji
      have := hT j
      omega
    · have := sum_take_mono α.blocks (show i + 1 ≤ j by omega)
      omega
  · intro hnc
    obtain ⟨i, hi, h1, h2⟩ := exists_between_of_not_cut α.blocks (M - 1 - k) (by omega)
      (by omega) (by simpa [hs] using hnc)
    have e1 := hT i
    have e2 := hT (i + 1)
    refine ⟨i, ?_, ?_⟩ <;> rw [mem_ribbonCells] <;> refine ⟨i, hi, rfl, ?_, ?_⟩ <;> omega

end SkewRibbonPeriod
