/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2SingleCellN20.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2SingleCellHead
import SkewRestorationClock.Compensation.Comp2PairCorner

/-!
# The spanning head of the `N = 20` mate has the residue `e e_w^t`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof) at the mate `pairMate` (`p = 3`, `w = 2`, span `20`): the window
`[3, 5]` of the proper board has the flags `{3}`, `{5}`, so its head is a single cell, and the
board has no input flag below `2`.  `pair_single_cell_residue`: the cleared residue of its
two-sided matrix at the pole `h_2 = 0` is `-coframeTensor 2 1 1`, that is both coframe series
are `1` through degree `2`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Cell PowerSeries

theorem pairMate_window_cols :
    (Finset.univ.filter fun j : Fin (2 + 1) =>
      winEmb 3 2 (by decide +kernel : 3 + (2 + 1) ≤ Prof.span pairMate + 1) j ∈
        Finset.univ.image (Prof.properCol pairMate)) = {0} := by
  decide +kernel

theorem pairMate_window_rows :
    (Finset.univ.filter fun j : Fin (2 + 1) =>
      winEmb 3 2 (by decide +kernel : 3 + (2 + 1) ≤ Prof.span pairMate + 1) j ∈
        Finset.univ.image (Prof.properRow pairMate)) = {Fin.last 2} := by
  decide +kernel

theorem pairMate_no_low_input :
    ∀ y : Fin (Prof.span pairMate + 1), (y : ℕ) < 2 →
      y ∉ Finset.univ.image (Prof.properRow pairMate) := by
  decide +kernel

theorem pair_single_cell_residue :
    HasClearedLiveMatrix (markedCapRawEval 2) (0 : markedCapLowerField 2)
      (-twoSided 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        (Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1)))
      (-coframeTensor 2 1 1) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have hw : 3 + (2 + 1) ≤ Prof.span pairMate + 1 := by rw [hsp]; norm_num
  have hc1 : IsCut (Prof.properPaddedInverse pairMate) 3 := pairG_boardCuts.1
  have hc2 : IsCut (Prof.properPaddedInverse pairMate) (3 + (2 + 1)) := pairG_cut6
  have hblk := isPaddedInverse_blk hL hw hc1 hc2
  rw [pairMate_window_cols, pairMate_window_rows] at hblk
  refine single_cell_head_residue hblk hL (Prof.properPadded_zero_notMem pairMate)
    (by rw [hsp]; norm_num) pairG_boardCuts.1 ?_
  intro x y _ hy
  refine hL.col_eq_zero x y ?_
  exact pairMate_no_low_input y hy

end SkewRestorationClock.Compensation
