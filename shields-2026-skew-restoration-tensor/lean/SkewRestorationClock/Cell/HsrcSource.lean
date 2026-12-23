/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/HsrcSource.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopSrc

/-!
# The source heads are its own initial block plus a first row

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`lem:free-stop`:
"On the source only first-row modifications occur").

`hsrcN_of_data`: for the board data `D` at a window `s`, the principal blocks of the source at `s` in both
reads are those at the window `0` plus a first row (`proj_blk_row_eq` with the source inclusions of `D`), and
the paired first rows of the mate equal those of the source (`enter_observed_first` at `u = 1`).  This is
`hsrc_of_data` without the equality of the initial blocks of source and mate.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries Matrix

variable {m w s : ℕ}

theorem hsrcN_of_data (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1) :
    ∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m D.LF jtSeries) s s (w + 1) =
        Operators.blk (projOp m D.LF jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) =
        Operators.blk (projOp m (antiT D.LF) jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gm ∧
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 +
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 = gp + gm := by
  obtain ⟨hF', h0F', -⟩ := board_antiT D.hF D.h0F D.hlastF
  have rowP := proj_blk_row_eq D.hF hF' D.h0F h0F' D.hws D.cF1 D.cF2 D.cF0 D.hIp D.hCp
  have rowM : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) i j =
        Operators.blk (projOp m (antiT D.LF) jtSeries) 0 0 (w + 1) i j := by
    have hFF : IsPaddedInverse (mulMat m jtSeries) (antiT (antiT D.LF)) D.CF D.IF := by
      rw [antiT_antiT]; exact D.hF
    exact proj_blk_row_eq hF' hFF h0F' D.h0F D.hws D.cG1 D.cG2 D.cG0 D.hIm D.hCm
  have zP := proj_blk_first_row_zero D.hF D.h0F hw0 D.cF0
  have zM := proj_blk_first_row_zero hF' h0F' hw0 D.cG0
  refine ⟨fun j => Operators.blk (projOp m D.LF jtSeries) s s (w + 1) 0 j,
    fun j => Operators.blk (projOp m (antiT D.LF) jtSeries) s s (w + 1) 0 j, ?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [zP]
    · simp [hi, rowP i hi j]
  · ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, e0, Pi.single_apply]
    by_cases hi : i = 0
    · subst hi; simp [zM]
    · simp [hi, rowM i hi j]
  · funext j
    simp only [Pi.add_apply]
    exact first_row_sum_of_data D j

end SkewRestorationClock.Cell
