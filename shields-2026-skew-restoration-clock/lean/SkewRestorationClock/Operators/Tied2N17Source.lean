/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2N17Corners

/-!
# The corners and heights of the `N = 17` source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case): the source `n17Mate` (`p = 3`, `w = 2`, `M = 5`, span `17`) has
columns `{1, 3, 4, 6, 7, 9, 12, 13, 15}` and rows `{2, 3, 5, 6, 8, 11, 12, 14, 15}`.

* The heights `H(3 j + 2) = 1` for `j < 5` (`n17Mate_heights_p3`, `n17Mate_heights_m1`).
* At the window `9` the plain read selects the column `9` and the row `11` (the corner is nonzero,
  `n17Mate_corner9`), and the turned read has a cut at `11` (the plain board has a cut at `7`), so its corner
  vanishes (`n17Mate_corner9T_zero`): exactly one of the two corners is nonzero (`n17Mate_hone`).
* The corners at the end windows `3` and `12` vanish in both readings (`n17Mate_zF`, `n17Mate_zF'`,
  `n17Mate_zG`, `n17Mate_zG'`), by the cuts at `4`, `13` and the turned cuts `5`, `14`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Strip Matrix PowerSeries

theorem n17Mate_heights_p3 : ∀ j, j < 5 → heightB n17Mate.cells (j * 3 + 2) = 1 := by
  obtain ⟨h2, h14, h8, h11, h5⟩ := n17Mate_heights
  intro j hj
  interval_cases j
  · exact h2
  · exact h5
  · exact h8
  · exact h11
  · exact h14

theorem n17Mate_heights_m1 : ∀ j, j < 5 → heightB n17Mate.cells ((j + 1) * 3 - 1) = 1 := by
  intro j hj
  have := n17Mate_heights_p3 j hj
  rwa [show (j + 1) * 3 - 1 = j * 3 + 2 by omega]

theorem n17Mate_natC : natC n17Mate = {1, 3, 4, 6, 7, 9, 12, 13, 15} := by decide +kernel

theorem n17Mate_natR : natR n17Mate = {2, 3, 5, 6, 8, 11, 12, 14, 15} := by decide +kernel

theorem n17Mate_cut_of_hAt {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 17)
    (h : hAt (profRows n17Mate, profCols n17Mate) d = 0) :
    IsCut (Prof.properPaddedInverse n17Mate) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic n17Mate hd1 (by rw [n17Mate_span]; omega) ?_
  have := hAt_eq_heightB n17Mate (fun h => by have := cols_pos _ h; omega)
    (profRows_zero_notMem _) (k := k) (by rw [n17Mate_span]; omega)
  show heightB n17Mate.cells k = 1
  omega

theorem n17Mate_hAt_cuts : hAt (profRows n17Mate, profCols n17Mate) 4 = 0 ∧
    hAt (profRows n17Mate, profCols n17Mate) 7 = 0 ∧
    hAt (profRows n17Mate, profCols n17Mate) 9 = 0 ∧
    hAt (profRows n17Mate, profCols n17Mate) 12 = 0 ∧
    hAt (profRows n17Mate, profCols n17Mate) 13 = 0 := by
  rw [n17Mate_rows, n17Mate_cols]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem n17Mate_cut4 : IsCut (Prof.properPaddedInverse n17Mate) 4 :=
  n17Mate_cut_of_hAt (by norm_num) (by norm_num) n17Mate_hAt_cuts.1

theorem n17Mate_cut7 : IsCut (Prof.properPaddedInverse n17Mate) 7 :=
  n17Mate_cut_of_hAt (by norm_num) (by norm_num) n17Mate_hAt_cuts.2.1

theorem n17Mate_cut9 : IsCut (Prof.properPaddedInverse n17Mate) 9 :=
  n17Mate_cut_of_hAt (by norm_num) (by norm_num) n17Mate_hAt_cuts.2.2.1

theorem n17Mate_cut12 : IsCut (Prof.properPaddedInverse n17Mate) 12 :=
  n17Mate_cut_of_hAt (by norm_num) (by norm_num) n17Mate_hAt_cuts.2.2.2.1

theorem n17Mate_cut13 : IsCut (Prof.properPaddedInverse n17Mate) 13 :=
  n17Mate_cut_of_hAt (by norm_num) (by norm_num) n17Mate_hAt_cuts.2.2.2.2

theorem n17MateT_cut {d e : ℕ} (h : IsCut (Prof.properPaddedInverse n17Mate) e)
    (hde : Prof.span n17Mate + 1 - d = e) :
    IsCut (antiT (Prof.properPaddedInverse n17Mate)) d :=
  isCut_antiT_of (Prof.properPaddedInverse n17Mate) (d := d) (by rw [hde]; exact h)

/-- **The plain corner of the source at the window `9` is nonzero**: the local selection is the column
`0` and the row `2`. -/
theorem n17Mate_corner9 :
    Operators.blk (Prof.properPaddedInverse n17Mate) (3 * 3) (3 * 3) (2 + 1) 0 (Fin.last 2) ≠ 0 := by
  have hw : 9 + (2 + 1) ≤ Prof.span n17Mate + 1 := by rw [n17Mate_span]; norm_num
  have hc1 : IsCut (Prof.properPaddedInverse n17Mate) 9 := n17Mate_cut9
  have hc2 : IsCut (Prof.properPaddedInverse n17Mate) (9 + (2 + 1)) := n17Mate_cut12
  have e := window_corner_one (Prof.isPaddedInverse_properPaddedInverse n17Mate) hw hc1 hc2
    (by
      ext x
      rw [Operators.mem_winSel_iff, natSet_image_properCol, n17Mate_natC]
      fin_cases x <;> decide)
    (by
      ext x
      rw [Operators.mem_winSel_iff, natSet_image_properRow, n17Mate_natR]
      fin_cases x <;> decide)
  intro h
  have h' : Operators.blk (Prof.properPaddedInverse n17Mate) 9 9 (2 + 1) 0 (Fin.last 2) = 0 := h
  rw [h', zero_mul] at e
  exact zero_ne_one e

/-- **The turned corner of the source at the window `9` vanishes**: the turned board has a cut at `11`. -/
theorem n17Mate_corner9T_zero :
    Operators.blk (antiT (Prof.properPaddedInverse n17Mate)) (3 * 3) (3 * 3) (2 + 1) 0
      (Fin.last 2) = 0 :=
  corner_zero_of_cut_between (d := 11) (by rw [n17Mate_span]; norm_num) (n17MateT_cut n17Mate_cut7
    (by rw [n17Mate_span])) (by norm_num) (by norm_num)

/-- **The source has exactly one nonzero corner at the window `9`** (the plain one), in the shape of the
hypothesis `hone` of `neighbors_both_blocks_chart` at `s = 3`, `p = 3`, `w = 2`. -/
theorem n17Mate_hone :
    (Operators.blk (Prof.properPaddedInverse n17Mate) (3 * 3) (3 * 3) (2 + 1) 0 (Fin.last 2) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse n17Mate)) (3 * 3) (3 * 3) (2 + 1) 0
          (Fin.last 2) ≠ 0) ∨
      (Operators.blk (Prof.properPaddedInverse n17Mate) (3 * 3) (3 * 3) (2 + 1) 0
          (Fin.last 2) ≠ 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse n17Mate)) (3 * 3) (3 * 3) (2 + 1) 0
          (Fin.last 2) = 0) :=
  Or.inr ⟨n17Mate_corner9, n17Mate_corner9T_zero⟩

theorem n17Mate_zF :
    Operators.blk (Prof.properPaddedInverse n17Mate) (1 * 3) (1 * 3) (2 + 1) 0 (Fin.last 2) = 0 :=
  corner_zero_of_cut_between (d := 4) (by rw [n17Mate_span]; norm_num) n17Mate_cut4 (by norm_num)
    (by norm_num)

theorem n17Mate_zF' :
    Operators.blk (antiT (Prof.properPaddedInverse n17Mate)) (1 * 3) (1 * 3) (2 + 1) 0
      (Fin.last 2) = 0 :=
  corner_zero_of_cut_between (d := 5) (by rw [n17Mate_span]; norm_num)
    (n17MateT_cut (d := 5) n17Mate_cut13 (by rw [n17Mate_span])) (by norm_num) (by norm_num)

theorem n17Mate_zG :
    Operators.blk (Prof.properPaddedInverse n17Mate) ((3 + 1) * 3) ((3 + 1) * 3) (2 + 1) 0
      (Fin.last 2) = 0 :=
  corner_zero_of_cut_between (d := 13) (by rw [n17Mate_span]; norm_num) n17Mate_cut13 (by norm_num)
    (by norm_num)

theorem n17Mate_zG' :
    Operators.blk (antiT (Prof.properPaddedInverse n17Mate)) ((3 + 1) * 3) ((3 + 1) * 3) (2 + 1) 0
      (Fin.last 2) = 0 :=
  corner_zero_of_cut_between (d := 14) (by rw [n17Mate_span]; norm_num)
    (n17MateT_cut (d := 14) n17Mate_cut4 (by rw [n17Mate_span])) (by norm_num) (by norm_num)

end SkewRestorationClock.Cell
