/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPhaseTransfer
import SkewRestorationBash.PureCellH8Assembly

/-!
# The zero table is determined by its gauge and its flags

Two native reads with the same gauge and the same zero-board rows and columns have the same
normalized zero table, whichever board witnesses the flags.
-/

namespace SkewRestorationBash

theorem zeroModel_eq_of_flags {w : ℕ} (N N' : H8NativeRead w) (hg : capSeriesGauge w N'.gauge = capSeriesGauge w N.gauge)
    (hr : N'.zero.rows = N.zero.rows) (hc : N'.zero.cols = N.zero.cols) :
    N'.zeroModel = N.zeroModel := by
  unfold H8NativeRead.zeroModel
  rw [hg]
  exact normalized_inverse_eq_of_board_flags N'.zero N.zero _ hr hc

end SkewRestorationBash
