/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2SpanningCorner
import SkewRestorationClock.Compensation.Comp2PairCorner

/-!
# The residue of the spanning head of the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof) at the mate `pairMate` (`p = 3`, `w = 2`, span `20`): the window `[3, 5]`
of the proper board has the cuts at `3` and `6` and the nonzero corner `L[3, 5]`
(`pairMate_corner_ne_zero`), so it is a spanning head, and the board has the cut after its first
window (`pairG_boardCuts`).  `pair_spanning_head_residue`: its two-sided matrix has the cleared
residue `-coframeTensor 2 u v` at the root of its monic Schur scalar, `u`, `v` of constant
coefficient one.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Cell PowerSeries

theorem pair_spanning_head_residue :
    ∃ (α : markedCapLowerField 2) (u v : PowerSeries (markedCapLowerField 2)),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval 2) α
        (-twoSided 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
          (Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1)))
        (-coframeTensor 2 u v) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have hw : 3 + (2 + 1) ≤ Prof.span pairMate + 1 := by rw [hsp]; norm_num
  have hc1 : IsCut (Prof.properPaddedInverse pairMate) 3 := pairG_boardCuts.1
  have hc2 : IsCut (Prof.properPaddedInverse pairMate) (3 + (2 + 1)) := pairG_cut6
  have hblk := isPaddedInverse_blk hL hw hc1 hc2
  exact spanning_head_residue_of_corner (by norm_num) hblk pairMate_corner_ne_zero hL
    (Prof.properPadded_zero_notMem pairMate) (by rw [hsp]; norm_num) hc1

end SkewRestorationClock.Compensation
