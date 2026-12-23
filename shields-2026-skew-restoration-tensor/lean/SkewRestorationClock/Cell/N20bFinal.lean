/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/N20bFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bPivot
import SkewRestorationClock.Cell.B20Pivot
import SkewRestorationClock.Cell.B20Y

/-!
# The first internal head of the `N = 20` mate, with no argument

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

`b20Mate_firstHeadBetween_final` is `b20Mate_firstHeadBetween_of_pivot` with the pivot
(`b20Mate_pivot`) and `lem:free-stop` (`b20Mate_hy1`) supplied.  It is the instance of
`firstHeadBetween_single_occ` at `b20Mate` with every hypothesis discharged: the counts at the owning
color (`b20_counts`), `lem:enter` at `s = 3` and its terminal output, `eq:free-first`, the pivot and
the zero deviation.  The conclusion also holds by computation (`b20Mate_firstHeadBetween_direct`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows

theorem b20Mate_firstHeadBetween_final :
    FirstHeadBetween b20C' b20I' 3 18 2 b20F_hbm b20F_hw0 b20F_hws :=
  b20Mate_firstHeadBetween_of_pivot b20Mate_pivot.1 b20Mate_pivot.2
    (fun Y hY0 hp _ => b20Mate_hy1 Y hY0 hp)

end SkewRestorationClock.Cell
