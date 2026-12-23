/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PairP4W1
import SkewRestorationClock.Cell.CopyCuts
import SkewRestorationClock.Windows.BordersWinRot
import SkewRestorationClock.Strip.Band

/-!
# The first internal head of the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`).

The window `[p, p + w] = [4, 5]` is not a positive component of the proper flags of `p4Src`, of
`p4Mate` or of their rotations.  The component `[4, 9]` opens at `p` for `p4Mate` and for the
rotation of `p4Src`; `[8, 13]` for `p4Src` and for the rotation of `p4Mate`.  The corner
`L[p, p + w]` of the proper board vanishes for `p4Src` and, in the turned read, for `p4Mate`
(cut at `5`, cut at `13`).  Its nonvanishing in the other read is the exact numerical statement
of `scripts/p4_first_head.py`, not a theorem here.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Grid
  SkewRestorationClock.Strip

theorem p4Src_not_head : ¬ IsPosComp (profRows p4Src, profCols p4Src) 4 5 := by
  rw [p4Src_flags, isPosComp_iff_bdd]; decide +kernel

theorem p4Mate_not_head : ¬ IsPosComp (profRows p4Mate, profCols p4Mate) 4 5 := by
  rw [p4Mate_flags, isPosComp_iff_bdd]; decide +kernel

theorem p4Src_rot_comp : IsPosComp (profRows p4Src.rotate, profCols p4Src.rotate) 4 9 := by
  rw [profRows_rotate, profCols_rotate, p4Src_span, p4Src_rows, p4Src_cols, isPosComp_iff_bdd]
  decide +kernel

theorem p4Mate_rot_comp : IsPosComp (profRows p4Mate.rotate, profCols p4Mate.rotate) 8 13 := by
  rw [profRows_rotate, profCols_rotate, p4Mate_span, p4Mate_rows, p4Mate_cols, isPosComp_iff_bdd]
  decide +kernel

theorem p4Src_rot_not_head : ¬ IsPosComp (profRows p4Src.rotate, profCols p4Src.rotate) 4 5 := by
  rw [profRows_rotate, profCols_rotate, p4Src_span, p4Src_rows, p4Src_cols, isPosComp_iff_bdd]
  decide +kernel

theorem p4Mate_rot_not_head :
    ¬ IsPosComp (profRows p4Mate.rotate, profCols p4Mate.rotate) 4 5 := by
  rw [profRows_rotate, profCols_rotate, p4Mate_span, p4Mate_rows, p4Mate_cols, isPosComp_iff_bdd]
  decide +kernel

/-- **The corner of the proper board of `p4Src` at the head vanishes** (cut at `5`). -/
theorem p4Src_corner_zero :
    Operators.blk (Prof.properPaddedInverse p4Src) 4 4 (1 + 1) 0 (Fin.last 1) = 0 := by
  have h5 : hAt (profRows p4Src, profCols p4Src) (4 + 1) = 0 := by
    rw [p4Src_rows, p4Src_cols]; decide +kernel
  have c5 : IsCut (Prof.properPaddedInverse p4Src) 5 := by
    refine isCut_properPadded_generic p4Src (by norm_num) (by rw [p4Src_span]; norm_num) ?_
    have := hAt_eq_heightB p4Src (fun h => by have := cols_pos _ h; omega)
      (profRows_zero_notMem _) (k := 4) (by rw [p4Src_span]; norm_num)
    show heightB p4Src.cells 4 = 1
    omega
  exact c5 4 5 (by norm_num) le_rfl

/-- **The corner of the turned proper board of `p4Mate` at the head vanishes** (cut at `13`). -/
theorem p4Mate_corner_zero_turn :
    Operators.blk (antiT (Prof.properPaddedInverse p4Mate)) 4 4 (1 + 1) 0 (Fin.last 1) = 0 := by
  have h13 : hAt (profRows p4Mate, profCols p4Mate) (12 + 1) = 0 := by
    rw [p4Mate_rows, p4Mate_cols]; decide +kernel
  have c13 : IsCut (Prof.properPaddedInverse p4Mate) 13 := by
    refine isCut_properPadded_generic p4Mate (by norm_num) (by rw [p4Mate_span]; norm_num) ?_
    have := hAt_eq_heightB p4Mate (fun h => by have := cols_pos _ h; omega)
      (profRows_zero_notMem _) (k := 12) (by rw [p4Mate_span]; norm_num)
    show heightB p4Mate.cells 12 = 1
    omega
  have e : Prof.span p4Mate + 1 - 5 = 13 := by rw [p4Mate_span]
  have c5 : IsCut (antiT (Prof.properPaddedInverse p4Mate)) 5 :=
    SkewRestorationClock.Cell.isCut_antiT_of (Prof.properPaddedInverse p4Mate) (d := 5) (by rw [e]; exact c13)
  exact c5 4 5 (by norm_num) le_rfl

end SkewRestorationClock.Cell
