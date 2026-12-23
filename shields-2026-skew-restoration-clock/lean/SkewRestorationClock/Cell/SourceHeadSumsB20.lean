/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.SourceHeadSumsAssembly
import SkewRestorationClock.Cell.FreeFirstSettingB20
import SkewRestorationClock.Cell.N20bUnique

/-!
# `SourceHeadSums` at the `N = 20`b pair, from the chart

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): the three shapes of `SourceHeadSums` for the source
`b20Partner` of the proper legal chart `b20ChartP` (pitch `3`, width `2`, outer of span `6`) and
its Schur mate `b20Mate`.  Every hypothesis of `sourceHeadSums_of_chart_source` is satisfied
(heights `H_D(1) = H_D(4) = 1`), so it is not vacuous.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words Matrix PowerSeries

theorem b20_sourceHeadSums_chart :
    ∃ S : Setting 3 2 5 pairF b20Partner b20Mate,
      SourceHeadSums S (boardW (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        (Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
            (Prof.span b20Mate - 2) (Prof.span b20Mate - 2) (2 + 1) +
          Operators.blk (projOp (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate))
            jtSeries) (Prof.span b20Mate - 2) (Prof.span b20Mate - 2) (2 + 1)) := by
  have hwin := b20_windows
  rw [b20_f_mate] at hwin
  obtain ⟨S, -⟩ := hwin
  refine ⟨S, ?_⟩
  exact sourceHeadSums_of_chart_source (p := 3) (w := 2) (M' := 5) b20Schur.symm
    b20ChartP_proper.1 b20Partner_chartOf b20ChartP_proper.2 (by decide +kernel)
    (by decide +kernel) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel) S
    rfl

end SkewRestorationClock.Cell
