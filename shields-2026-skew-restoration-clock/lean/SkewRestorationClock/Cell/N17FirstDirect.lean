/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.N17First

/-!
# The conclusion of the first-head argument at the `N = 17` mate, by computation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, two free first heads).

At the proper selections of `n17Mate` with `a = 3`, `b = 15`, `w = 2` the statement
`FirstHeadBetween` holds by computation (`n17Mate_firstHeadBetween_direct`), as at `b20Mate`
(`b20Mate_firstHeadBetween_direct`).  It is a statement about the two selections only.
`n17Mate_firstHeadBetween` proves the same statement from board data with count hypotheses over
every `PoleExp`, which are unsatisfiable (`Cell.hPc_unsat`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows

theorem n17Mate_firstHeadBetween_direct :
    FirstHeadBetween n17C n17I 3 15 2 n17_hbm n17_hw0 n17_hws := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

end SkewRestorationClock.Cell
