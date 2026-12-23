/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.SourceCellBlocks
import SkewRestorationClock.Cell.FreeFirstSettingB20
import SkewRestorationClock.Cell.N20bUnique

/-!
# `eq:cell-blocks` for the source cell at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): `b20_sourceCellBlocks` is `source_cell_blocks` at the source `b20Partner` of the
chart `b20ChartP` (pitch `3`, width `2`, outer span `6`) with the `Setting` of the mate `b20Mate`: a
witness that every hypothesis of `source_cell_blocks` is satisfied.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words Matrix PowerSeries

theorem b20_sourceCellBlocks :
    ∃ S : Setting 3 2 5 pairF b20Partner b20Mate,
      ∃ (hsK : Prof.span (compProfile (S.O₁.flags.comp 0 S.O₁.r_pos)) = 3 + 2)
        (hgs : S.O₁.a 1 + (3 + 2) ≤ Prof.span b20Partner),
        CellBlocksAt b20Partner (compProfile (S.O₁.flags.comp 0 S.O₁.r_pos)) 3 2 hsK (S.O₁.a 1)
          hgs := by
  have hwin := b20_windows
  rw [b20_f_mate] at hwin
  obtain ⟨S, -⟩ := hwin
  have hsK : Prof.span (compProfile (S.O₁.flags.comp 0 S.O₁.r_pos)) = 3 + 2 := S.span_comp₁ S.O₁.r_pos
  have hgs : S.O₁.a 1 + (3 + 2) ≤ Prof.span b20Partner := by
    have hb := (posComp_b (S.O₁.flags.comp 0 S.O₁.r_pos)).1
    have h1 := (rows_lt_span b20Partner (by simpa [profRows] using hb)).le
    have h2 := S.O₁.e_eq 0 S.O₁.r_pos
    simp only [zero_add] at h2
    omega
  exact ⟨S, hsK, hgs, source_cell_blocks (M' := 5) b20ChartP_proper.1 b20Partner_chartOf
    b20ChartP_proper.2 b20ChartP_width' (by rw [b20ChartP_span']) (by norm_num) (by norm_num) S
    rfl hsK hgs⟩

end SkewRestorationClock.Cell
