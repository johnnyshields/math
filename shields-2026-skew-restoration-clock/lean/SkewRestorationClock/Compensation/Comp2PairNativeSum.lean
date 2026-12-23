/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairNativeChoices
import SkewRestorationClock.Compensation.Comp2AffineLine

/-!
# The native residue sum at the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "The two native choices have different corners [...] so every native
residue off that unit vanishes.  For `k = 1` actual occurrences at this pole the residue sum is thus
`k e e_w^t`", and "Subtraction leaves the companion on the native affine line, so `eq:flags`
identifies it too", at the mate `pairMate`, window `[3, 5]`.

* `pair_native_residue_sum`: the two-sided matrices of the two native choices `Z_1` (the single
  cell, the head of the mate) and `Z_0` (any padded inverse with the flags of `Z_0`) have the
  cleared residue `-coframeTensor 2 1 1` at the pole `0`; `exists_Z0_padded_inverse` witnesses the
  hypothesis.
* `pair_companion_native`: a padded inverse of the window on the affine line between the two native
  padded inverses is one of them.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Cell PowerSeries

/-- **The native residue sum at the first head of the mate.** -/
theorem pair_native_residue_sum
    {L0 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField}
    (hL0 : IsPaddedInverse (mulMat 2 jtSeries) L0 {0, 1} {0, 2}) :
    HasClearedLiveMatrix (markedCapRawEval 2) (0 : markedCapLowerField 2)
      (-twoSided 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
          (Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1)) +
        -twoSided 2 (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) L0)
      (-coframeTensor 2 1 1) := by
  have h := cleared_live_matrix_add (markedCapRawEval 2) (0 : markedCapLowerField 2)
    pair_single_cell_residue (pair_Z0_residue_zero hL0 0)
  rwa [add_zero] at h

/-- **A padded inverse of the window on the affine line between the two native choices is one of
them.**  `L1` is the window of the mate, `L0` a padded inverse with the flags of `Z_0`. -/
theorem pair_companion_native
    {L L0 : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField} {C I : Finset (Fin (2 + 1))}
    (hL : IsPaddedInverse (mulMat 2 jtSeries) L C I)
    (hL0 : IsPaddedInverse (mulMat 2 jtSeries) L0 {0, 1} {0, 2}) (c : LambdaField)
    (hline : L = Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1) +
      c • (L0 - Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1))) :
    L = Operators.blk (Prof.properPaddedInverse pairMate) 3 3 (2 + 1) ∨ L = L0 := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hbase := Prof.isPaddedInverse_properPaddedInverse pairMate
  have hw : 3 + (2 + 1) ≤ Prof.span pairMate + 1 := by rw [hsp]; norm_num
  have hblk := isPaddedInverse_blk hbase hw pairG_boardCuts.1 pairG_cut6
  rw [pairMate_window_cols, pairMate_window_rows] at hblk
  exact padded_on_affine_line hL hblk hL0 (Or.inl (by decide)) c hline

end SkewRestorationClock.Compensation
