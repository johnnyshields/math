/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.OneStartN1
import SkewRestorationClock.Cell.CellCorner

/-!
# Witness for the common cell corner and the starts count

At the source `p4Src` and its Schur mate `p4Mate` (pitch `4`, width `1`, a single cell `[4, 9]` of the
mate) the hypotheses of `cellBlocksCount_of_cells` and `hκ_of_cells` hold, so the theorems are not
vacuous.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation SkewRestorationClock.Probes
  PowerSeries Matrix

/-- The cell corners of `p4Src` and `p4Mate` are a common nonzero constant. -/
theorem p4_cell_corner :
    ∃ κ : LambdaField, κ ≠ 0 ∧
      (∀ g y, IsPosComp (profRows p4Src, profCols p4Src) g y → y = g + (4 + 1) →
        Operators.ext (Prof.properPaddedInverse p4Src) g y = κ) ∧
      (∀ g y, IsPosComp (profRows p4Mate, profCols p4Mate) g y → y = g + (4 + 1) →
        Operators.ext (Prof.properPaddedInverse p4Mate) g y = κ) :=
  hκ_of_cells p4K p4Schur (by norm_num) p4Mate_cells_unique p4K_Kwin

/-- The starts count of `p4Src` and `p4Mate` at pitch `4` and width `1`. -/
theorem p4_cellBlocksCount : CellBlocksCount p4Src p4Mate 4 1 :=
  cellBlocksCount_of_cells p4K p4Schur (by rw [p4Src_span]; norm_num) (by norm_num) (by norm_num)
    p4Mate_cells_unique p4K_Kwin

end SkewRestorationClock.Cell
