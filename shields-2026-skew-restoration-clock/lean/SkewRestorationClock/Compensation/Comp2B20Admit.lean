/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2B20X1
import SkewRestorationClock.Compensation.Comp2AdmitX1
import SkewRestorationClock.Cell.B20E

/-!
# The admission test at the first head of the `N = 20b` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, `lem:admit-test`).

`X_1 = 0` at the first internal head of `b20Mate` (`b20Mate_x1_zero`) and `eq:free-first`
(`b20_hfree`) give `π (A - T)|_{R_0} = 0`, hence the inclusion of the terminal support pair of the
cell `b20Cell` in its initial pair.  The identifications of the end heads with those of the cell
are `b20G_window_heads` and `b20G_T_plus`.  No hypothesis is left: this is the instance of
`terminalInInitial_of_x1_zero` at the second pair with a cell, so the \(X_1=0\) branch is
witnessed at two pairs.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Strip Matrix
  PowerSeries

/-- **The admission test at the first head of the `N = 20b` mate**, with no hypothesis. -/
theorem b20_terminalInInitial : TerminalInInitial 3 2 b20Cell.cells := by
  obtain ⟨O, -⟩ := b20Mate_profileOcc
  obtain ⟨LY, CY, IY, hY⟩ := b20G_childBoard_exists O O.r_pos
  obtain ⟨hhead, hgram⟩ := b20G_window_heads O O.r_pos hY
  have hcut := b20G_childCuts O O.r_pos hY
  exact terminalInInitial_of_x1_zero b20Cell (b := 18) (by norm_num) b20Cell_span (by norm_num)
    (Prof.properPaddedInverse b20Mate) LY (b20G_child_eq_cell O O.r_pos hY) hcut hcut
    hhead (b20G_T_plus O O.r_pos hY) (fun i hi => hgram i hi) b20Mate_x1_zero b20_hfree

theorem b20Mate_hAt_twelve : hAt (profRows b20Mate, profCols b20Mate) 12 = 1 := by
  rw [b20Mate_rows, b20Mate_cols]; decide +kernel

/-- **`H_K(w) = H_K(p - 1) = 1` for the cell of the `N = 20b` mate.** -/
theorem b20Cell_height_two : heightB b20Cell.cells 2 = 1 := by
  have h := heightB_compProfile b20Mate b20Mate_comp (by rw [b20Mate_span]; norm_num)
    (j := 2) (by norm_num)
  have h2 := hAt_eq_heightB b20Mate (fun h => by have := cols_pos _ h; omega)
    (profRows_zero_notMem _) (k := 11) (by rw [b20Mate_span]; norm_num)
  rw [b20Mate_hAt_twelve] at h2
  rw [show (9 : ℕ) + 2 = 11 from rfl] at h
  rw [h]; omega

/-- **`prop:admission` at the `N = 20b` mate**: the cell admits a legal mark of pitch `3` and
width `2`. -/
theorem b20_admitsLegalMark : AdmitsLegalMark 3 2 b20Cell.cells :=
  admitsLegalMark_of_inclusion (Profile.isConnectedSkew_cells b20Cell) (by norm_num)
    (by norm_num) (by rw [Prof.span_cells]; exact b20Cell_span.trans (by norm_num))
    b20Cell_height_two b20Cell_height_two b20_terminalInInitial

end SkewRestorationClock.Cell
