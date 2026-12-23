/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinThinComposite.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinB20Body
import SkewRestorationClock.Grid.ThinChartExists
import SkewRestorationClock.Grid.ThinCuts

/-!
# The composite of `rowFive` over the thin outer `(2, 2, 2, 1)/(1)`, as a profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`), at the nonribbon chart with a thin head: pitch `4`, width `1`, outer span `5`,
`M = 5`, span `21`.

`thinComp` is the profile of `rowFive.compose thinOuter` with `4` rows.  Its proper flags are
columns `{4, 8, 16}` and rows `{5, 13, 17}`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell
  SkewRestorationClock.Grid

def thinComp : Profile 3 where
  r := ![5, 9, 9, 5]
  g := ![1, 5, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem thinComp_span : Prof.span thinComp = 21 := by decide +kernel
theorem thinComp_rows : profRows thinComp = {5, 13, 17} := by decide +kernel
theorem thinComp_cols : profCols thinComp = {4, 8, 16} := by decide +kernel

theorem thinComp_composite :
    normalize thinComp.cells = normalize (rowFive.compose thinOuter) := by decide +kernel

/-- The heights of the closed word at the window boundaries of the heads `1` and `4`
(`M = 5`, `p = 4`, `w = 1`): `H(1) = H(3) = H(5) = H(15) = H(17) = H(19) = 1`. -/
theorem thinComp_height_one : heightB thinComp.cells 1 = 1 := by decide +kernel
theorem thinComp_height_three : heightB thinComp.cells 3 = 1 := by decide +kernel
theorem thinComp_height_five : heightB thinComp.cells 5 = 1 := by decide +kernel
theorem thinComp_height_fifteen : heightB thinComp.cells 15 = 1 := by decide +kernel
theorem thinComp_height_seventeen : heightB thinComp.cells 17 = 1 := by decide +kernel
theorem thinComp_height_nineteen : heightB thinComp.cells 19 = 1 := by decide +kernel

/-- The profile `thinComp` is the profile `thinParentProfile` of the parent of the chart
`(rowFive, thinOuter)`. -/
theorem thinComp_eq_thinParentProfile : thinComp = thinParentProfile := rfl

end SkewRestorationClock.Windows
