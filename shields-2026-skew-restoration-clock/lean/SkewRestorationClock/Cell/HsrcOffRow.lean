/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopSrc

/-!
# `hsrc` of `lem:free-stop` from the equality of the initial blocks off the first row

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "On the source only first-row modifications occur."

`hsrc_of_data_offRow` is `hsrc_of_data` with the equality of the initial blocks of the source and of the mate
(`hiniP`, `hiniM`) asked only off the first row (the first rows of the initial blocks of both boards vanish,
`proj_blk_first_row_zero`).  The word equality `hwF`, `hwL` of the first and last `w + 1` words gives it
(`hini_of_window_words`); what is consumed is the identification of the source head `N_σ` with the mate's
`A_σ` off the first row, in each read.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

variable {m w s : ℕ}

theorem hsrc_of_data_offRow (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hiniP : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m D.LF jtSeries) 0 0 (w + 1) i j =
        Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) i j)
    (hiniM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT D.LF) jtSeries) 0 0 (w + 1) i j =
        Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1) i j) :
    ∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m D.LF jtSeries) s s (w + 1) =
        Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) =
        Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1) +
          Matrix.vecMulVec (e0 w) gm ∧
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 +
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 = gp + gm := by
  obtain ⟨hF', h0F', -⟩ := board_antiT D.hF D.h0F D.hlastF
  obtain ⟨hH', h0H', -⟩ := board_antiT D.hH D.h0H D.hlastH
  have rowP := proj_blk_row_eq D.hF hF' D.h0F h0F' D.hws D.cF1 D.cF2 D.cF0 D.hIp D.hCp
  have rowM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) i j =
        Operators.blk (projOp m (antiT D.LF) jtSeries) 0 0 (w + 1) i j := by
    have hFF : IsPaddedInverse (mulMat m jtSeries) (antiT (antiT D.LF)) D.CF D.IF := by
      rw [antiT_antiT]; exact D.hF
    exact proj_blk_row_eq hF' hFF h0F' D.h0F D.hws D.cG1 D.cG2 D.cG0 D.hIm D.hCm
  have zP := proj_blk_first_row_zero D.hF D.h0F hw0 D.cF0
  have zM := proj_blk_first_row_zero hF' h0F' hw0 D.cG0
  have zPH := proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0
  have zMH := proj_blk_first_row_zero hH' h0H' hw0 D.cK0
  refine ⟨fun j => Operators.blk (projOp m D.LF jtSeries) s s (w + 1) 0 j,
    fun j => Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) 0 j, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [zP, zPH]
    · simp [hi, ← hiniP i hi j, rowP i hi j]
  · ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [zM, zMH]
    · simp [hi, ← hiniM i hi j, rowM i hi j]
  · funext j
    simp only [Pi.add_apply]
    exact first_row_sum_of_data D j


end SkewRestorationClock.Cell
