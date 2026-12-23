-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/BridgeBoard.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/BridgeBoard.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/BridgeBoard.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Contraction.MinimumChild
import SkewRibbonPeriod.CellCut.Saturation.Core.BridgeSets

/-!
# The bead sets of a gap-0/1 board

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the description of the original beta lists used in
`eq:cell-mask-matching` and `eq:strip-indicators`.

For a gap-0/1 board with last column label `0`, a column label is a retained label (a gap-one edge
or the last column) or a common beta (a zero-gap edge value); a row label is the top label, a
common beta, or a gap-one retained label plus one.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

variable {s : ℕ} {X Y : Fin s → ℤ}

/-- A retained column label of the minimum child. -/
def RetVal (X Y : Fin s → ℤ) (hs : 1 ≤ s) (v : ℤ) : Prop := ∃ b, Y (colE X Y hs b) = v

/-- A common beta: the value of a zero-gap edge. -/
def ZeroEdge (X Y : Fin s → ℤ) (v : ℤ) : Prop :=
  ∃ j k : Fin s, k.val = j.val + 1 ∧ X k - Y j = 0 ∧ Y j = v

theorem retVal_iff (hs : 1 ≤ s) (v : ℤ) :
    RetVal X Y hs v ↔ Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = v ∨
      ∃ j : Fin s, j ∈ gapOne X Y ∧ Y j = v := by
  constructor
  · rintro ⟨b, hb⟩
    by_cases h : b.val < (gapOne X Y).card
    · rw [colE_lt hs h] at hb
      exact Or.inr ⟨_, geE_mem _, hb⟩
    · rw [colE_last hs h] at hb
      exact Or.inl hb
  · rintro (h | ⟨j, hj, hv⟩)
    · exact ⟨⟨(gapOne X Y).card, Nat.lt_succ_self _⟩, by
        rw [colE_last hs (by simp)]; exact h⟩
    · obtain ⟨x, hx⟩ := mem_geE_range.mpr hj
      refine ⟨⟨x.val, by have := x.2; omega⟩, ?_⟩
      rw [colE_lt hs x.2]
      simpa [hx] using hv

theorem exists_Y_iff (hs : 1 ≤ s)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1) (v : ℤ) :
    (∃ j, Y j = v) ↔ RetVal X Y hs v ∨ ZeroEdge X Y v := by
  constructor
  · rintro ⟨j, hj⟩
    by_cases hjs : j.val + 1 < s
    · rcases hg j ⟨j.val + 1, hjs⟩ rfl with h | h
      · exact Or.inr ⟨j, _, rfl, h, hj⟩
      · exact Or.inl ((retVal_iff hs v).mpr (Or.inr ⟨j, (mem_gapOne hjs).mpr h, hj⟩))
    · have : j = ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ := Fin.ext (by have := j.2; simp only; omega)
      subst this
      exact Or.inl ((retVal_iff hs v).mpr (Or.inl hj))
  · rintro (h | ⟨j, k, _, _, hj⟩)
    · rcases (retVal_iff hs v).mp h with h | ⟨j, _, hj⟩
      · exact ⟨_, h⟩
      · exact ⟨j, hj⟩
    · exact ⟨j, hj⟩

theorem exists_X_iff (hs : 1 ≤ s) (hY : StrictAnti Y)
    (hY0 : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0)
    (hg : ∀ j k : Fin s, k.val = j.val + 1 → X k - Y j = 0 ∨ X k - Y j = 1) (v : ℤ) :
    (∃ i, X i = v) ↔ v = X ⟨0, hs⟩ ∨ ZeroEdge X Y v ∨ (RetVal X Y hs (v - 1) ∧ v ≠ 1) := by
  have hpos : ∀ j : Fin s, j.val + 1 < s → 0 < Y j := by
    intro j hj
    have := hY (show j < (⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ : Fin s) from by
      rw [Fin.lt_def]; simp only; omega)
    omega
  constructor
  · rintro ⟨i, hi⟩
    by_cases h0 : i.val = 0
    · left; rw [← hi]; congr 1; exact Fin.ext h0
    · have hj : i.val - 1 + 1 = i.val := by omega
      have hjs : (i.val - 1) + 1 < s := by have := i.2; omega
      set j : Fin s := ⟨i.val - 1, by omega⟩ with hjdef
      have hk : (⟨j.val + 1, hjs⟩ : Fin s) = i := Fin.ext (by simp [hjdef]; omega)
      rcases hg j i (by simp [hjdef]; omega) with h | h
      · right; left; exact ⟨j, i, by simp [hjdef]; omega, h, by omega⟩
      · right; right
        refine ⟨(retVal_iff hs _).mpr (Or.inr ⟨j, ?_, by omega⟩), ?_⟩
        · rw [mem_gapOne hjs, hk]; exact h
        · have := hpos j hjs; omega
  · rintro (h | ⟨j, k, _, hk, hj⟩ | ⟨h, hne⟩)
    · exact ⟨⟨0, hs⟩, h.symm⟩
    · exact ⟨k, by omega⟩
    · rcases (retVal_iff hs _).mp h with h | ⟨j, hj, hv⟩
      · omega
      · have hjs := gapOne_lt hj
        exact ⟨⟨j.val + 1, hjs⟩, by have := (mem_gapOne hjs).mp hj; omega⟩

section Facts

variable (hs : 1 ≤ s) (hX : StrictAnti X) (hY : StrictAnti Y)
  (hY0 : Y ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 0)

include hs hY hY0 in
theorem Y_pos_of_lt {j : Fin s} (hj : j.val + 1 < s) : 0 < Y j := by
  have := hY (show j < (⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ : Fin s) from by
    rw [Fin.lt_def]; simp only; omega)
  omega

include hs hY hY0 in
theorem zeroEdge_pos {v : ℤ} (h : ZeroEdge X Y v) : 1 ≤ v := by
  obtain ⟨j, k, hk, _, hj⟩ := h
  have := Y_pos_of_lt hs hY hY0 (j := j) (by have := k.2; omega)
  omega

include hs hX in
theorem zeroEdge_le {v : ℤ} (h : ZeroEdge X Y v) : v ≤ X ⟨0, hs⟩ - 1 := by
  obtain ⟨j, k, hk, h0, hj⟩ := h
  have hk0 : (⟨0, hs⟩ : Fin s) < k := by rw [Fin.lt_def]; simp only; omega
  have := hX hk0
  omega

include hs hX hY hY0 in
theorem retVal_range (h2 : 2 ≤ X ⟨0, hs⟩) {v : ℤ} (h : RetVal X Y hs v) :
    0 ≤ v ∧ v ≤ X ⟨0, hs⟩ - 2 := by
  rcases (retVal_iff hs v).mp h with h | ⟨j, hj, hv⟩
  · omega
  · have hjs := gapOne_lt hj
    have h1 := (mem_gapOne hjs).mp hj
    have hk0 : (⟨0, hs⟩ : Fin s) < ⟨j.val + 1, hjs⟩ := by rw [Fin.lt_def]; simp only; omega
    have := hX hk0
    have := Y_pos_of_lt hs hY hY0 hjs
    omega

include hs hY hY0 in
theorem retVal_zeroEdge_disjoint {v : ℤ} (h : RetVal X Y hs v) (hz : ZeroEdge X Y v) : False := by
  obtain ⟨j, k, hk, h0, hj⟩ := hz
  rcases (retVal_iff hs v).mp h with h | ⟨j', hj', hv⟩
  · have := Y_pos_of_lt hs hY hY0 (j := j) (by have := k.2; omega)
    omega
  · have hjj : j' = j := hY.injective (by omega)
    subst hjj
    have hjs := gapOne_lt hj'
    have h1 := (mem_gapOne hjs).mp hj'
    have : k = ⟨j'.val + 1, hjs⟩ := Fin.ext hk
    subst this
    omega

include hs hX hY0 in
theorem zeroEdge_retVal_pred_false {v : ℤ} (hz : ZeroEdge X Y v) (h : RetVal X Y hs (v - 1))
    (hne : v ≠ 1) : False := by
  obtain ⟨j, k, hk, h0, hj⟩ := hz
  rcases (retVal_iff hs _).mp h with h | ⟨j', hj', hv⟩
  · omega
  · have hjs := gapOne_lt hj'
    have h1 := (mem_gapOne hjs).mp hj'
    have hkk : k = ⟨j'.val + 1, hjs⟩ := hX.injective (by omega)
    subst hkk
    have : j = j' := Fin.ext (by simp only at hk; omega)
    subst this
    omega

end Facts

end SkewRibbonPeriod
