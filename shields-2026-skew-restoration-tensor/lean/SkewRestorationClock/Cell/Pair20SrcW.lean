/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20SrcW.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Cells
import SkewRestorationClock.Cell.CopyHmate

/-!
# The multiplier `W` of the boards of the source of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

For every `ProfileOcc` `O` of the prime `pairF` on `pairSrc` (`p = 3`, `w = 2`, span `20`):
`pairSrc_window_heads`: the initial head and the multiplier `W` through degree `2` of the proper
board of the source agree with those of every child board.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- The proper board of the source has the cut at `3`. -/
theorem pairSrc_cut3 : IsCut (Prof.properPaddedInverse pairSrc) 3 := by
  have h3 : hAt (profRows pairSrc, profCols pairSrc) (2 + 1) = 0 := by
    rw [pairSrc_rows, pairSrc_cols]; decide +kernel
  refine isCut_properPadded_generic pairSrc (by norm_num) (by rw [pairSrc_span]; norm_num) ?_
  have := pairSrc_height 2 (by norm_num)
  show heightB pairSrc.cells 2 = 1
  omega

/-- **The first windows of the source board and of a child board agree.** -/
theorem pairSrc_window_heads {f : Lambda} (O : ProfileOcc pairSrc f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span pairSrc) (Prof.properPaddedInverse pairSrc) jtSeries)
        0 0 (2 + 1) = Operators.blk (projOp 5 LY jtSeries) 0 0 (2 + 1) ∧
      ∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) =
        coeff i (boardW (Prof.span pairSrc) (Prof.properPaddedInverse pairSrc) jtSeries) := by
  obtain ⟨e1, e2⟩ := pairSrc_childSel O hk h
  obtain ⟨-, -, k3, -⟩ := pairSrc_parentCuts
  have hsp : Prof.span pairSrc = 20 := pairSrc_span
  refine window_heads_of_sel (p := 3) (w := 2) (by norm_num) (by rw [hsp]; norm_num)
    (Prof.isPaddedInverse_properPaddedInverse pairSrc) (Prof.properPadded_zero_notMem pairSrc)
    h.1 (ischild_zero_last O.mate hk h).1 (pairSrc_childCuts O hk h) (pairSrc_childCuts O hk h)
    pairSrc_cut3 k3 ?_ ?_ ?_ ?_
  · intro x
    rw [mem_imgCol, e1]
    fin_cases x <;> simp [pairSrc_cols]
  · intro x
    rw [mem_imgRow, e2]
    fin_cases x <;> simp [pairSrc_rows]
  · intro x
    rw [e2, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairSrc_rows]
    fin_cases x <;> simp [hsp]
  · intro x
    rw [e1, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairSrc_cols]
    fin_cases x <;> simp [hsp]

end SkewRestorationClock.Cell
