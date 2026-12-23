/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CopyTerminal
import SkewRestorationClock.Cell.B20MateGram

/-!
# Instances of the general terminal-block statements

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `lem:windows`).

* `terminal_blocks_of_sel` is instantiated, with all hypotheses, at the `p = 4`, `w = 1` mate by
  `p4G_terminal` (`Cell/P4MateGram`).
* `childBoard_eq_cell` is instantiated here at an occurrence of `pairF` on `b20Mate`
  (`b20_childBoard_eq_cell_witness`), with a child board from `b20G_childBoard_exists`.
* `terminal_blocks_of_endSel` and `hWag_of_endSel` have no instance: no pair has `EndSelAgree` for
  its cell profile proved.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Grid

/-- **A witness for the hypotheses of `childBoard_eq_cell`**: an occurrence `O` of `pairF` on
`b20Mate` with a child board of occurrence `0`.  `childBoard_eq_cell O hk h` applies to it. -/
theorem b20_childBoard_eq_cell_witness :
    ∃ (O : ProfileOcc b20Mate pairF 5) (_ : 0 < O.r)
      (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O.mate 0 LY CY IY := by
  obtain ⟨O, -⟩ := b20Mate_profileOcc
  obtain ⟨LY, CY, IY, h⟩ := b20G_childBoard_exists O O.r_pos
  have := childBoard_eq_cell O O.r_pos h
  exact ⟨O, O.r_pos, LY, CY, IY, h⟩

end SkewRestorationClock.Cell
