/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2HeadDev
import SkewRestorationClock.Windows.BordersWinCornerFlags
import SkewRestorationClock.Cell.Pair20MateGram

/-!
# The plain corner of the first head of the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column».

`pairMate_corner_one_ne_zero`: the window `[3, 5]` of the proper board of `pairMate` is a single
cell (flags `{0}`, `{2}`), so the plain corner of the head `1` is nonzero.  Together with
`Cell.pairMate_headDev_one` the head `1` is an instance of the covered-opposite clause with a nonzero
corner; the corner-free clause adds nothing there.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell SkewRestorationClock.Windows

/-- The plain corner of the head `1` of the `N = 20` mate is nonzero. -/
theorem pairMate_corner_one_ne_zero :
    blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1) 0 (Fin.last 2) ≠ 0 := by
  refine corner_ne_zero_of_flags pairMate (by rw [pairMate_span]; norm_num) pairMate_cut3
    pairG_cut6 ?_ ?_ ?_ ?_
  · rw [pairMate_cols]; decide
  · intro k h1 h2
    rw [pairMate_cols]
    interval_cases k <;> decide
  · rw [pairMate_rows]; decide
  · intro k h1
    rw [pairMate_rows]
    interval_cases k <;> decide

/-- The head `1` of the `N = 20` mate: nonzero plain corner and vanishing deviation. -/
theorem pairMate_corner_one_dev :
    blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1) 0 (Fin.last 2) ≠ 0 ∧
      Cell.headDev (Prof.properPaddedInverse pairMate) 3 2 1 = 0 :=
  ⟨pairMate_corner_one_ne_zero, Cell.pairMate_headDev_one⟩

end SkewRestorationClock.Compensation
