/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBridgeRow
import SkewRestorationBash.Exit.StraightHeadBridgeCol

/-!
# The pure-cell exit for straight-row and straight-column source marks

The free-grid head and seam words are proved for the source marks whose overlap is a straight row
or a straight column with a gap in the period, so the restricted pure-cell exit holds for them.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

theorem topologyChartExitAtFor_cells_row {n : ℕ} (hJ : JointPackage n) :
    TopologyChartExitAtFor RowMark (n + 1) .cells :=
  topologyChartExitAtFor_cells_of_free_grids hJ (cellsHeadsFree_row hJ) (cellsSeamsFree_row hJ)

theorem topologyChartExitAtFor_cells_col {n : ℕ} (hJ : JointPackage n) :
    TopologyChartExitAtFor ColMark (n + 1) .cells :=
  topologyChartExitAtFor_cells_of_free_grids hJ (cellsHeadsFree_col hJ) (cellsSeamsFree_col hJ)

end SkewRestorationBash
