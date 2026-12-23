/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.FreeHeadsFlags
import SkewRestorationClock.Cell.PairN20b
import SkewRestorationClock.Cell.PairN17

/-!
# `Cell.FirstHeadBetween` at the free heads of the four held profiles

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`) and «Whole components and the two end windows» (`lem:windows`).

`FreeHeadsBetweenAt H p w M` is the free clause of `FreeHeadsBetweenInput` at one mate `H`: every
head `j`, `1 ≤ j < M`, outside every large interval of `H` has `Cell.FirstHeadBetween` of the proper
board of every profile of `H`, at the windows `j p` and `M p`.

The held profiles (`p = 3`, `w = 2`):

* `b20Mate` (`N = 20`, `M = 6`): the large interval `(a, l) = (3, 1)` (the cell `[9, 14]`) covers
  the heads `3, 4`; the free heads are `1, 2, 5`.
* `b20Partner` (`N = 20`, `M = 6`): the large interval `(2, 1)` (the cell `[6, 11]`) covers the
  heads `2, 3`; the free heads are `1, 4, 5`.
* `n17Mate`, `n17Partner` (`N = 17`, `M = 5`): the free heads are `1, 2, 3, 4`.

At each free head the statement is a finite check on the proper flags (`FlagsBetween`, by
`decide +kernel`).  No instance of `FreeHeadsBetweenInput` beyond these four mates is asserted.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Words

/-- **The free clause of `FreeHeadsBetweenInput` at one mate `H`.** -/
def FreeHeadsBetweenAt (H : Diagram) (p w M : ℕ) : Prop :=
  ∀ j, 1 ≤ j → j < M → (∀ a l, LargeMateComp H p w a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      ∀ (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1) (hws : j * p + (w + 1) ≤ Prof.span PH + 1)
        (hbm : M * p + w = Prof.span PH),
        Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
          (Finset.univ.image (Prof.properRow PH)) (j * p) (M * p) w hbm hw0 hws

/-- **The free heads of `b20Mate`.** -/
theorem b20Mate_freeHeads : FreeHeadsBetweenAt Cell.b20Mate.cells 3 2 6 := by
  intro j hj1 hj6 hfree r PH v hH hw0 hws hbm
  have hsp : Prof.span PH = Prof.span Cell.b20Mate := by
    rw [Cell.b20Mate_span]; omega
  have hlarge : LargeMateComp Cell.b20Mate.cells 3 2 3 1 :=
    ⟨10, Cell.b20Mate, 0, (translate_zero).symm, 9, 14, Cell.b20Mate_comp, by norm_num,
      by norm_num, by norm_num⟩
  have hj : j = 1 ∨ j = 2 ∨ j = 5 := by
    by_contra hne
    exact hfree 3 1 hlarge ⟨by omega, by omega⟩
  refine firstHeadBetween_of_flags Cell.b20Mate PH v hH hsp hbm hw0 hws ?_
  rw [Cell.b20Mate_rows, Cell.b20Mate_cols]
  rcases hj with rfl | rfl | rfl <;> decide +kernel

/-- **The free heads of `b20Partner`.** -/
theorem b20Partner_freeHeads : FreeHeadsBetweenAt Cell.b20Partner.cells 3 2 6 := by
  intro j hj1 hj6 hfree r PH v hH hw0 hws hbm
  have hsp : Prof.span PH = Prof.span Cell.b20Partner := by
    rw [Cell.b20Partner_span]; omega
  have hlarge : LargeMateComp Cell.b20Partner.cells 3 2 2 1 :=
    ⟨10, Cell.b20Partner, 0, (translate_zero).symm, 6, 11, Cell.b20Partner_comp, by norm_num,
      by norm_num, by norm_num⟩
  have hj : j = 1 ∨ j = 4 ∨ j = 5 := by
    by_contra hne
    exact hfree 2 1 hlarge ⟨by omega, by omega⟩
  refine firstHeadBetween_of_flags Cell.b20Partner PH v hH hsp hbm hw0 hws ?_
  rw [Cell.b20Partner_rows, Cell.b20Partner_cols]
  rcases hj with rfl | rfl | rfl <;> decide +kernel

/-- **The free heads of `n17Mate`**: every head `1, …, 4`. -/
theorem n17Mate_freeHeads : FreeHeadsBetweenAt Cell.n17Mate.cells 3 2 5 := by
  intro j hj1 hj5 _ r PH v hH hw0 hws hbm
  have hsp : Prof.span PH = Prof.span Cell.n17Mate := by
    rw [Cell.n17Mate_span]; omega
  refine firstHeadBetween_of_flags Cell.n17Mate PH v hH hsp hbm hw0 hws ?_
  rw [Cell.n17Mate_rows, Cell.n17Mate_cols]
  obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals decide +kernel

/-- **The free heads of `n17Partner`**: every head `1, …, 4`. -/
theorem n17Partner_freeHeads : FreeHeadsBetweenAt Cell.n17Partner.cells 3 2 5 := by
  intro j hj1 hj5 _ r PH v hH hw0 hws hbm
  have hsp : Prof.span PH = Prof.span Cell.n17Partner := by
    rw [Cell.n17Partner_span]; omega
  refine firstHeadBetween_of_flags Cell.n17Partner PH v hH hsp hbm hw0 hws ?_
  rw [Cell.n17Partner_rows, Cell.n17Partner_cols]
  obtain rfl | rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  all_goals decide +kernel

end SkewRestorationClock.Domino
