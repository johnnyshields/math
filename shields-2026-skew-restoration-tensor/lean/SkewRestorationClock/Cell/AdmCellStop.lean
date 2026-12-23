/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellStop.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopChartFinal
import SkewRestorationClock.Cell.FreeStopSpan
import SkewRestorationClock.Cell.CellStartOfComp

/-!
# The stop at a start as `StopAt D k` for the board data of `lem:enter`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`, `prop:admission`): "stop at the first `k ≥ 2` with `X_k = 0`, at latest at `a`".

`stopAt_of_starts`: for the board data `D` at the window `s`, the initial blocks of source and mate
agreeing in both reads, the source rows at `k s` initial (`chart_source_rows_initial`), and a cell of
the mate board starting at `k s` in the plain or the turned read, `StopAt D k` (`stop_of_start_plain`,
`stop_of_start_turned`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

theorem stopAt_of_starts {m w s k : ℕ} (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hiniP : Operators.blk (projOp m D.LF jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1))
    (hiniM : Operators.blk (projOp m (antiT D.LF) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1))
    (sP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m D.LF jtSeries) (k * s) (k * s) (w + 1) i j =
        Operators.blk (projOp m D.LF jtSeries) 0 0 (w + 1) i j)
    (sM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m (antiT D.LF) jtSeries) (k * s) (k * s) (w + 1) i j =
        Operators.blk (projOp m (antiT D.LF) jtSeries) 0 0 (w + 1) i j)
    (hstart : CellStartY s w (k * s) D.LH ∨ CellStartY s w (k * s) (antiT D.LH)) :
    StopAt D k := by
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT D.hH D.h0H D.hlastH
  have hz : ∀ j, Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) 0 j = 0 := fun j =>
    proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0 j
  have hzT : ∀ j, Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1) 0 j = 0 := fun j =>
    proj_blk_first_row_zero hH' h0H' hw0 D.cK0 j
  unfold StopAt
  rcases hstart with hP | hT
  · obtain ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs1, -⟩ := hP
    exact stop_of_start_plain R hg hcA D.cH0 hC hI hs1 hz
  · obtain ⟨C, I, W, g, y, R, hg, hcA, hC, hI, hs1, -⟩ := hT
    exact stop_of_start_turned D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH D.hχ hiniP hiniM sP sM R hg
      hcA D.cK0 hC hI hs1 hz hzT

end SkewRestorationClock.Cell
