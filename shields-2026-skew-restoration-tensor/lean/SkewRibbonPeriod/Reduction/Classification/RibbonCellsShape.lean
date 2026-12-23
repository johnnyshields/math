-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Classification/RibbonCellsShape.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Classification/RibbonCellsShape.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Classification/RibbonCellsShape.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Classification.RibbonShape

/-!
# The ribbon of a composition has the shape of its cut set

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`: "for ribbon parents, the classification of ribbon Schur equality by
composition-factor reversal ...").

`ribbonShape_ribbonCells`: the ribbon of a composition `α` of positive weight `M` has the
`RibbonShape` with weight `M` and cut set `properCuts α`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation

theorem drop_sum_add_take_sum {M : ℕ} (α : Composition M) (i : ℕ) :
    (α.blocks.take i).sum + (α.blocks.drop i).sum = M := by
  rw [← List.sum_append, List.take_append_drop, α.blocks_sum]

theorem drop_sum_anti {M : ℕ} (α : Composition M) {i j : ℕ} (h : i ≤ j) :
    (α.blocks.drop j).sum ≤ (α.blocks.drop i).sum := by
  have := sum_take_mono α.blocks h
  have := drop_sum_add_take_sum α i
  have := drop_sum_add_take_sum α j
  omega

theorem drop_sum_succ_lt {M : ℕ} (α : Composition M) {i : ℕ} (hi : i < α.blocks.length) :
    (α.blocks.drop (i + 1)).sum < (α.blocks.drop i).sum := by
  rw [List.drop_eq_getElem_cons hi, List.sum_cons]
  have := α.blocks_pos (List.getElem_mem hi)
  omega

theorem ribbonShape_ribbonCells {M : ℕ} (α : Composition M) (hM : 0 < M) :
    RibbonShape (ribbonCells α hM) M (properCuts α) := by
  have hs := α.blocks_sum
  have h0 : (α.blocks.drop 0).sum = M := by simpa using hs
  have hlen : (α.blocks.drop α.blocks.length).sum = 0 := by simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ hx
    rw [mem_ribbonCells] at hx
    obtain ⟨i, hi, rfl, hlo, hhi⟩ := hx
    have := drop_sum_anti α (Nat.zero_le i)
    simp only [content]
    omega
  · intro k hk
    classical
    have hex : ∃ j, (α.blocks.drop j).sum ≤ k := ⟨α.blocks.length, by omega⟩
    set j := Nat.find hex with hj
    have hj1 : (α.blocks.drop j).sum ≤ k := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro e
      rw [e] at hj1
      omega
    have hj2 : ¬ (α.blocks.drop (j - 1)).sum ≤ k := Nat.find_min hex (by omega)
    have hjl : j ≤ α.blocks.length := Nat.find_min' hex (by simp)
    refine ⟨((j - 1 : ℕ) : ℤ), ?_⟩
    rw [mem_ribbonCells]
    refine ⟨j - 1, by omega, rfl, ?_, ?_⟩
    · have : j - 1 + 1 = j := by omega
      rw [this]
      omega
    · omega
  · intro a a' k h h'
    rw [mem_ribbonCells] at h h'
    obtain ⟨i, hi, rfl, hlo, hhi⟩ := h
    obtain ⟨i', hi', hai, hlo', hhi'⟩ := h'
    have : i = i' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have := drop_sum_anti α (show i + 1 ≤ i' by omega)
        omega
      · have := drop_sum_anti α (show i' + 1 ≤ i by omega)
        omega
    subst this
    omega
  · rintro a k h hk
    rw [mem_ribbonCells] at h
    obtain ⟨i, hi, rfl, hlo, hhi⟩ := h
    have hT := drop_sum_add_take_sum α i
    by_cases hc : M - 1 - k ∈ properCuts α
    · rw [if_pos hc]
      rw [mem_properCuts_iff_take α hM] at hc
      obtain ⟨j, hj0, hjl, hx⟩ := hc
      -- the cut forces k + 1 to be the end of row i
      have hT' := drop_sum_add_take_sum α j
      have hk1 : k + 1 = (α.blocks.drop j).sum := by omega
      have hji : j = i := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · have := drop_sum_anti α (show j + 1 ≤ i by omega)
          have := drop_sum_succ_lt α (show j < α.blocks.length by omega)
          omega
        · have := drop_sum_anti α (show i + 1 ≤ j by omega)
          omega
      subst hji
      rw [mem_ribbonCells]
      refine ⟨j - 1, by omega, by omega, ?_, ?_⟩
      · have : j - 1 + 1 = j := by omega
        rw [this]
        omega
      · have := drop_sum_succ_lt α (show j - 1 < α.blocks.length by omega)
        have e : j - 1 + 1 = j := by omega
        rw [e] at this
        omega
    · rw [if_neg hc]
      have hne : k + 1 ≠ (α.blocks.drop i).sum := by
        intro e
        apply hc
        rw [mem_properCuts_iff_take α hM]
        refine ⟨i, ?_, hi, by omega⟩
        by_contra hi0
        have : i = 0 := by omega
        subst this
        omega
      rw [mem_ribbonCells]
      refine ⟨i, hi, rfl, ?_, ?_⟩ <;> omega

end SkewRibbonPeriod
