-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/BetaHeights.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/BetaHeights.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/BetaHeights.lean (dependency closure of the cell admission)
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Ring

/-!
# Diagonal heights from full beta lists

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Marked charts, boundary words, and
Jacobi-Trudi data" (`sec:charts`, `eq:height-beta`, `eq:intro-bits`, `lem:core-class`).

For finite sets `X`, `Y` of integers, the height at content `k` is
`#{y in Y : y <= k} - #{x in X : x <= k}`.  The step of the height is the difference of the two
membership indicators, and deleting a common beta from both lists leaves every height unchanged.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- The diagonal height at content `k` of the beta lists `X` (columns) and `Y` (rows). -/
def height (X Y : Finset ℤ) (k : ℤ) : ℤ :=
  ((Y.filter (· ≤ k)).card : ℤ) - (X.filter (· ≤ k)).card

/-- The membership indicator of an integer in a finite set. -/
def indicator (S : Finset ℤ) (k : ℤ) : ℤ := if k ∈ S then 1 else 0

theorem card_filter_le_step (S : Finset ℤ) (k : ℤ) :
    ((S.filter (· ≤ k)).card : ℤ) = (S.filter (· ≤ k - 1)).card + indicator S k := by
  unfold indicator
  by_cases hk : k ∈ S
  · have h : S.filter (· ≤ k) = insert k (S.filter (· ≤ k - 1)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hxk⟩
        by_cases hxe : x = k
        · exact Or.inl hxe
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (rfl | ⟨hx, hxk⟩)
        · exact ⟨hk, le_rfl⟩
        · exact ⟨hx, by omega⟩
    rw [h, Finset.card_insert_of_notMem (by simp)]
    simp [hk]
  · have h : S.filter (· ≤ k) = S.filter (· ≤ k - 1) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hxk⟩
        exact ⟨hx, by
          have : x ≠ k := fun h => hk (h ▸ hx)
          omega⟩
      · rintro ⟨hx, hxk⟩
        exact ⟨hx, by omega⟩
    rw [h]
    simp [hk]

/-- The height increment is the row indicator minus the column indicator (`eq:intro-bits`). -/
theorem height_step (X Y : Finset ℤ) (k : ℤ) :
    height X Y k - height X Y (k - 1) = indicator Y k - indicator X k := by
  unfold height
  rw [card_filter_le_step X k, card_filter_le_step Y k]
  ring

/-- The two choices `(0,0)` and `(1,1)` of the boundary bits have the same height increment. -/
theorem height_step_eq_of_indicators (X Y X' Y' : Finset ℤ) (k : ℤ)
    (h : indicator Y k - indicator X k = indicator Y' k - indicator X' k) :
    height X Y k - height X Y (k - 1) = height X' Y' k - height X' Y' (k - 1) := by
  rw [height_step, height_step, h]

/-- Deleting a common beta from both lists preserves every diagonal height (`eq:height-beta`). -/
theorem height_erase_common (X Y : Finset ℤ) {c : ℤ} (hX : c ∈ X) (hY : c ∈ Y) (k : ℤ) :
    height (X.erase c) (Y.erase c) k = height X Y k := by
  have key : ∀ S : Finset ℤ, c ∈ S →
      (((S.erase c).filter (· ≤ k)).card : ℤ) =
        (S.filter (· ≤ k)).card - (if c ≤ k then 1 else 0) := by
    intro S hc
    rw [Finset.filter_erase]
    by_cases hck : c ≤ k
    · have : c ∈ S.filter (· ≤ k) := Finset.mem_filter.2 ⟨hc, hck⟩
      rw [Finset.card_erase_of_mem this, Nat.cast_sub (Finset.card_pos.2 ⟨c, this⟩)]
      simp [hck]
    · have : c ∉ S.filter (· ≤ k) := fun h => hck (Finset.mem_filter.1 h).2
      rw [Finset.erase_eq_of_notMem this]
      simp [hck]
  unfold height
  rw [key X hX, key Y hY]
  split_ifs <;> ring

end SkewRibbonPeriod
