-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/SpliceFeas.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/SpliceFeas.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/SpliceFeas.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.SpliceHeights

/-!
# Feasibility of the parent boards at the two contacts

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The nonzero contact proper minor is weakly
feasible."

For the parent labels with the height data of a connected diagram, deleting one row `a` and the
bottom column `0`, or the top row `N` and one column `t`, leaves a feasible board
(`feas_erase_row`, `feas_erase_col`); these are the boards the contact generator must keep
nonvanishing.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts

section Feas

variable {rows cols : Finset ℤ} {N : ℤ}

/-- Deleting any row `a` and the bottom column `0`. -/
theorem feas_erase_row (H : Heights rows cols N) {a : ℤ} (ha : a ∈ rows) (h0 : 0 ∈ cols) :
    Feas (rows.erase a) (cols.erase 0) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [card_erase_of_mem ha, card_erase_of_mem h0, H.card_eq]
  · have e1 := cnt_erase' (S := rows) a x
    have e2 := cnt_erase' (S := cols) 0 x
    have hle := H.le x
    have hp := H.pos x
    have haN := H.X_sub a ha
    change cnt (cols.erase 0) x ≤ cnt (rows.erase a) x
    simp only [ha, h0, true_and] at e1 e2
    by_cases hx1 : 1 ≤ x
    · by_cases hxN : x ≤ a
      · have := hp hx1 (by omega)
        split_ifs at e1 e2 <;> omega
      · split_ifs at e1 e2 <;> omega
    · split_ifs at e1 e2 <;> omega

/-- Deleting the top row `N` and any column `t`. -/
theorem feas_erase_col (H : Heights rows cols N) (hN : N ∈ rows) {t : ℤ} (ht : t ∈ cols) :
    Feas (rows.erase N) (cols.erase t) := by
  refine ⟨?_, fun x => ?_⟩
  · rw [card_erase_of_mem hN, card_erase_of_mem ht, H.card_eq]
  · have e1 := cnt_erase' (S := rows) N x
    have e2 := cnt_erase' (S := cols) t x
    have hle := H.le x
    have hp := H.pos x
    have hN1 := H.X_sub N hN
    change cnt (cols.erase t) x ≤ cnt (rows.erase N) x
    simp only [hN, ht, true_and] at e1 e2
    by_cases hx1 : 1 ≤ x
    · by_cases hxN : x ≤ N
      · have := hp hx1 hxN
        split_ifs at e1 e2 <;> omega
      · have c1 : cnt cols x = 0 := by
          unfold cnt; rw [card_eq_zero, filter_eq_empty_iff]
          intro y hy; have := (H.Y_sub y hy).2; omega
        split_ifs at e1 e2 <;> omega
    · have c1 : cnt cols x = cols.card := by
        unfold cnt; rw [filter_true_of_mem]
        intro y hy; have := (H.Y_sub y hy).1; omega
      have c2 : cnt rows x = rows.card := by
        unfold cnt; rw [filter_true_of_mem]
        intro y hy; have := (H.X_sub y hy).1; omega
      have := (H.Y_sub t ht).1
      have := H.card_eq
      split_ifs at e1 e2 <;> omega

end Feas

end SkewRibbonPeriod
