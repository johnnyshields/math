/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.LemCellBlocks
import SkewRestorationClock.Cell.CrossB20

/-!
# `lem_cell_blocks_mate` at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): `b20_cellBlocks` is `eq:cell-blocks` for the cell `[9, 14]` of the mate
`b20Mate`, the diagram `K = b20Cell` of `lem:windows`, the chart `b20ChartP` of the source
`b20Partner` (pitch `3`, width `2`, outer span `6`): a witness that every hypothesis of
`lem_cell_blocks_mate` is satisfied at the pair.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Windows

theorem b20_cellBlocks :
    CellBlocksAt b20Mate b20Cell 3 2 (by rw [b20Cell_span]) 9 (by rw [b20Mate_span]; norm_num) := by
  obtain ⟨hini, hterm⟩ := hini_hterm_of_windowsAgree b20Mate b20Cell (b := 18) (p := 3) (w := 2)
    (by norm_num) (by norm_num) (by rw [b20Mate_span]) (by rw [b20Cell_span]) b20Cell_windowsAgree
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  have c3 : IsCut (Prof.properPaddedInverse b20Cell) 3 :=
    Strip.isCut_properPadded_generic b20Cell (by norm_num) (by rw [b20Cell_span]; norm_num)
      (by simpa using b20Cell_heights)
  have c1 : IsCut (Prof.properPaddedInverse b20Cell) (2 + 1) :=
    Strip.isCut_properPadded_generic b20Cell (by norm_num) (by rw [b20Cell_span]; norm_num)
      (by simpa using b20Cell_heights)
  have h := lem_cell_blocks_mate (f := pairF) (M' := 5) b20Cell b20Schur.symm b20ChartP_proper.1
    b20Partner_chartOf b20ChartP_proper.2 b20ChartP_width' (by rw [b20ChartP_span'])
    (by norm_num) (by norm_num) (by rw [b20Cell_span]) c1 c3
    (fun j hj => hini j (by omega))
    (fun c hc => by
      have := hterm (2 - c) (by omega)
      rwa [show 18 + (2 - c) = Prof.span b20Mate - c by omega,
        show 3 + (2 - c) = 3 + 2 - c by omega] at this)
    (fun A B h hl => b20Mate_cells_unique A B h (by omega)) b20_Kwin
  exact h.2.1 9 (by rw [hsp]; norm_num) b20Mate_comp

end SkewRestorationClock.Cell
