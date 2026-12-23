/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/P4SrcW.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.P4Cells
import SkewRestorationClock.Cell.CopyHmate

/-!
# The multiplier `W` of the boards of the source of the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

For every `ProfileOcc` `O` of `p4F` on `p4Mate`, `p4M_window_heads`: the initial head and the
multiplier `W` through degree `1` of the proper board of the source agree with those of every child
board.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- The proper board of the source has the cut at `2`, and its turn has the cut at `2`. -/
theorem p4M_cut2 : IsCut (Prof.properPaddedInverse p4Mate) 2 ∧
    IsCut (antiT (Prof.properPaddedInverse p4Mate)) 2 := by
  have h2 : hAt (profRows p4Mate, profCols p4Mate) (1 + 1) = 0 := by
    rw [p4Mate_rows, p4Mate_cols]; decide +kernel
  have h16 : hAt (profRows p4Mate, profCols p4Mate) (15 + 1) = 0 := by
    rw [p4Mate_rows, p4Mate_cols]; decide +kernel
  have c2 : IsCut (Prof.properPaddedInverse p4Mate) 2 := by
    refine isCut_properPadded_generic p4Mate (by norm_num) (by rw [p4Mate_span]; norm_num) ?_
    have := p4M_height 1 (by norm_num)
    show heightB p4Mate.cells 1 = 1
    omega
  have c16 : IsCut (Prof.properPaddedInverse p4Mate) 16 := by
    refine isCut_properPadded_generic p4Mate (by norm_num) (by rw [p4Mate_span]; norm_num) ?_
    have := p4M_height 15 (by norm_num)
    show heightB p4Mate.cells 15 = 1
    omega
  refine ⟨c2, isCut_antiT_of _ ?_⟩
  have e : Prof.span p4Mate + 1 - 2 = 16 := by rw [p4Mate_span]
  rw [e]; exact c16

/-- **The first windows of the source board and of a child board agree.** -/
theorem p4M_window_heads {f : Lambda} (O : ProfileOcc p4Mate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries)
        0 0 (1 + 1) = Operators.blk (projOp 5 LY jtSeries) 0 0 (1 + 1) ∧
      ∀ i, i ≤ 1 → coeff i (boardW 5 LY jtSeries) =
        coeff i (boardW (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries) := by
  obtain ⟨e1, e2⟩ := p4M_childSel O hk h
  obtain ⟨c2, cT2⟩ := p4M_cut2
  have hsp : Prof.span p4Mate = 17 := p4Mate_span
  obtain ⟨cc2, cc4⟩ := p4M_childCuts O hk h
  refine window_heads_of_sel (p := 4) (w := 1) (by norm_num) (by rw [hsp]; norm_num)
    (Prof.isPaddedInverse_properPaddedInverse p4Mate) (Prof.properPadded_zero_notMem p4Mate)
    h.1 (ischild_zero_last O.mate hk h).1 cc2 cc4 c2 cT2 ?_ ?_ ?_ ?_
  · intro x
    rw [mem_imgCol, e1]
    fin_cases x <;> simp [p4Mate_cols, p4C124]
  · intro x
    rw [mem_imgRow, e2]
    fin_cases x <;> simp [p4Mate_rows, p4C124]
  · intro x
    rw [e2, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow]
    simp only [p4C124, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p4Mate_rows]
    fin_cases x <;> simp [hsp]
  · intro x
    rw [e1, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol]
    simp only [p4C124, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p4Mate_cols]
    fin_cases x <;> simp [hsp]

end SkewRestorationClock.Cell
