/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/GridBaseCounterexample.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsGrid

/-!
# `GridBase` does not follow from the legality of the mark

`GridBase (ω ∘ A) p w M` says that the base points `p ≤ k < M p` of `ω ∘ A` (positions of closed
height `1`) have phase `w` or `p - 1`.  By `IsLegal.hwd_compose_private_ne_c`, at a private phase `z`
whose diagonal of the inner is a singleton the height of the composite is the height of the outer, so
base points occur at every singleton private diagonal of the inner over every `j` with outer height
`1`; `private_singletons` makes only `z = w` and `z = p - 1` singletons for every legal mark, not
every other private phase.

`not_gridBase_row`: the row inner of `5` cells (a legal mark of period `4` and width `1`) composed with
the row outer of `3` cells (span `3`) is the row of `13` cells, of height `1` everywhere, so `k = 6`
is a base point of phase `2 ∉ {1, 3}`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Strip SkewRestorationClock.Words

/-- The row of `5` cells as a marked inner: period `4`, width `1`. -/
def rowFive : MarkedInner where
  E := skewOf [5] []
  W := {(0, 0)}
  v := (0, 4)
  case := .a

theorem rowFive_legal : rowFive.IsLegal := by decide

theorem rowFive_compose : rowFive.compose (skewOf [3] []) = skewOf [13] [] := by decide

theorem rowFive_period : rowFive.period = 4 := by decide
theorem rowFive_width : rowFive.width = 1 := by decide

theorem height_row13 : heightB (skewOf [13] []) 6 = 1 := by
  rw [heightB_eq (by decide) (by decide)]
  decide

theorem not_gridBase_row : ¬ GridBase (rowFive.compose (skewOf [3] [])) 4 1 3 := by
  intro h
  rw [rowFive_compose] at h
  have := h 6 (by omega) (by omega) height_row13
  omega

end SkewRestorationClock.Grid
