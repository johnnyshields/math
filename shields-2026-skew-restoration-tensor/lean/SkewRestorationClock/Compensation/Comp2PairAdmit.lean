/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairAdmit.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairX1

/-!
# `prop:admission` at the `N = 20` pair

`prop:admission`: "When all large components are cell components, their common inner `K` admits a
legal mark of pitch `p`."  At the pair the cell is `pairCell`, the diagram of the positive component
`[6, 11]` of the mate (`p = 3`, `w = 2`).

* `pairCell_heights`: `H_K(w) = H_K(p - 1) = 1`.
* `pair_admitsLegalMark`: `AdmitsLegalMark 3 2 pairCell.cells` by the admission chain: the support
  inclusion `pair_terminalInInitial` (from `X_1 = 0` and `eq:free-first`) and the heights.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem pairMate_hAt_nine : hAt mateFlags 9 = 1 := by decide +kernel

/-- **`H_K(w) = H_K(p - 1) = 1` for the cell of the pair.** -/
theorem pairCell_height_two : heightB pairCell.cells 2 = 1 := by
  have h := heightB_compProfile pairMate pairMate_comp1 (by rw [pairMate_span]; norm_num)
    (j := 2) (by norm_num)
  have h2 := pairMate_height 8 (by norm_num)
  rw [pairMate_flags, pairMate_hAt_nine] at h2
  rw [show (6 : ℕ) + 2 = 8 from rfl] at h
  rw [h]; omega

/-- **`prop:admission` at the pair**: the cell admits a legal mark of pitch `3` and width `2`. -/
theorem pair_admitsLegalMark : AdmitsLegalMark 3 2 pairCell.cells :=
  admitsLegalMark_of_inclusion (Profile.isConnectedSkew_cells pairCell) (by norm_num)
    (by norm_num) (by rw [Prof.span_cells]; exact pairCell_span.trans (by norm_num))
    pairCell_height_two pairCell_height_two pair_terminalInInitial

end SkewRestorationClock.Cell
