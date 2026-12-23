/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.SourceHeadSumsEnd
import SkewRestorationClock.Cell.FreeFirstSettingB20
import SkewRestorationClock.Cell.N20bUnique
import SkewRestorationClock.Cell.CrossB20
import SkewRestorationClock.Cell.HeadLayoutP

/-!
# `sourceHeadSums_of_chart_source_weak` and `freeFirst_of_border_data` at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): the weakened `SourceHeadSums` theorem and `eq:free-first`
from the border data, applied to the chart `b20ChartP` of the source `b20Partner` (pitch `3`,
width `2`, outer span `6`) and the mate `b20Mate`, with the end cut of its first head
(`IsCut (properPaddedInverse b20Mate) 6`): a witness that the hypotheses are satisfiable.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words Matrix PowerSeries

theorem b20_freeFirst_of_border_data :
    ∀ x, rhoRow 2 (boardW (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries) 3 3
          (2 + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
          (Prof.span b20Mate - 2) (Prof.span b20Mate - 2) (2 + 1) *ᵥ x := by
  have hwin := b20_windows
  rw [b20_f_mate] at hwin
  obtain ⟨S, -⟩ := hwin
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  have hsa : 5 < S.O₂.a 1 := by
    rw [show S.O₂.a 1 = 9 from b20Mate_start S.O₂ S.O₂.r_pos]; norm_num
  have cF2 : IsCut (Prof.properPaddedInverse b20Mate) (3 + (2 + 1)) := by
    obtain ⟨-, -, c6, -, -, -, -⟩ := b20Mate_cuts
    exact c6
  have hfree : ¬ ∃ a l, LargeComp b20Mate 3 2 a l ∧ a ≤ 1 ∧ 1 ≤ a + l := by
    rintro ⟨a, l, ⟨A, B, hc, hl, hA, hB⟩, h1, h2⟩
    have e := b20Mate_cells_unique A B hc hl
    have hc' : IsPosComp (profRows b20Mate, profCols b20Mate) A (A + 5) := by
      rw [← e]; exact hc
    have hA9 := b20Mate_span5 A hc'
    omega
  exact freeFirst_of_border_data (M' := 5) b20Schur.symm b20ChartP_proper.1 b20Partner_chartOf
    b20ChartP_proper.2 b20ChartP_width' (by rw [b20ChartP_span']) (by norm_num) (by norm_num) S
    rfl hfree cF2
    (sourceHeadSums_of_chart_source_weak b20Schur.symm b20ChartP_proper.1 b20Partner_chartOf
      b20ChartP_proper.2 b20ChartP_width' (by rw [b20ChartP_span']) (by norm_num) (by norm_num)
      (by decide +kernel) S rfl (fun _ => by decide +kernel))

end SkewRestorationClock.Cell
