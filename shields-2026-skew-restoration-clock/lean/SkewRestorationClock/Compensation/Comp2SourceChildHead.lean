/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2NonspanFlags
import SkewRestorationClock.Cell.Pair20Cells

/-!
# The second window of a child board of the `N = 20` source has zero residue

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof) on the source `pairSrc` (`p = 3`, `w = 2`, span `20`).  A child board
`LY` of an occurrence of a prime of span `5` has the flags `{1, 3}`, `{2, 3}` and the cut at `3`
(`pairSrc_childSel`, `pairSrc_childCuts`), so its window `[3, 5]` omits row `5`: it is nonspanning
and its two-sided matrix has the cleared residue zero at every pole
(`pairSrc_child_window_residue_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Cell SkewRestorationClock.Grid PowerSeries

theorem pairSrc_child_window_residue_zero {f : Lambda} (O : ProfileOcc pairSrc f 5) {k : ℕ}
    (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) (α : markedCapLowerField 2) :
    HasClearedLiveMatrix (markedCapRawEval 2) α
      (-twoSided 2 (unitU 5 LY jtSeries) (Operators.blk LY 3 3 (2 + 1))) 0 := by
  obtain ⟨hCY, hIY⟩ := pairSrc_childSel O hk h
  have hc1 : IsCut LY 3 := pairSrc_childCuts O hk h
  have hc2 : IsCut LY (3 + (2 + 1)) := fun k l _ hl => ext_of_ge_right _ (by omega) k
  have hw : 3 + (2 + 1) ≤ 5 + 1 := by norm_num
  have hblk := isPaddedInverse_blk h.1 hw hc1 hc2
  refine nonspanning_flags_residue_zero (by norm_num) hblk (Or.inr ?_) h.1 ?_ (by norm_num) hc1 α
  · rw [hIY]
    intro hm
    have hm2 := (Finset.mem_filter.mp hm).2
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, winEmb, Fin.val_last] at hm2
    omega
  · rw [hCY]; simp [Fin.ext_iff]

end SkewRestorationClock.Compensation
