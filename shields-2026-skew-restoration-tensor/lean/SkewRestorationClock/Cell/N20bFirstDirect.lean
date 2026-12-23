/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/N20bFirstDirect.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bFirst

/-!
# The conclusion of the first-head argument at the `N = 20` mate, by computation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, two free first heads).

`FirstHeadBetween C I a b w` is a statement about the two selections only: the rows of the initial
window are rows of the head at `a`, the columns of the head are columns of the initial window or
`0`, and the terminal columns and non-rows are among those of the head.  At the proper selections
of `b20Mate` with `a = 3`, `b = 18`, `w = 2` it holds by computation
(`b20Mate_firstHeadBetween_direct`).  The consumers `firstHeadBetween_single(_occ)` and
`incl_of_unique_end_window_src` prove this statement from the board data; at this pair that
statement is already known, so the hypotheses of a consumer are what an instance tests.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows

theorem b20Mate_firstHeadBetween_direct :
    FirstHeadBetween b20C' b20I' 3 18 2 b20F_hbm b20F_hw0 b20F_hws := by
  unfold FirstHeadBetween Incl winSel
  decide +kernel

end SkewRestorationClock.Cell
