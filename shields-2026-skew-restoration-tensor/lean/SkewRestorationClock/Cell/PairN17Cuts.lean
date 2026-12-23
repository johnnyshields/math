/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairN17Cuts.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairN17

/-!
# The cuts at the first internal window of the `N = 17` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:enter`).

For the mate `n17Mate` and the partner `n17Partner` (`p = 3`, `w = 2`, span `17`) the proper board
`L` has the cuts at `3 = w + 1 = p`, `6 = p + w + 1` and `15 = span - w`, and its turn at `3` and
`6` (from the cuts of `L` at `15` and `12`).  These are the cut hypotheses of
`Operators.lem_enter_mate` at the window `s = 3` and of `firstHeadBetween_single` at `a = 3`,
`b = 15`.  At the `N = 20` pair no window has them (`pairMate_no_enter_window`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Grid
  SkewRestorationClock.Strip

private theorem n17_cut' {n : ℕ} (P : Profile n) (hsp : Prof.span P = 17) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : d ≤ 17) (h : hAt (profRows P, profCols P) d = 0) :
    IsCut (Prof.properPaddedInverse P) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic P hd1 (by omega) ?_
  have := hAt_eq_heightB P (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (k := k) (by omega)
  show heightB P.cells k = 1
  omega

theorem n17Mate_hAt' : hAt (profRows n17Mate, profCols n17Mate) 3 = 0 ∧
    hAt (profRows n17Mate, profCols n17Mate) 6 = 0 ∧
    hAt (profRows n17Mate, profCols n17Mate) 12 = 0 ∧
    hAt (profRows n17Mate, profCols n17Mate) 15 = 0 := by
  rw [n17Mate_rows, n17Mate_cols]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem n17Partner_hAt' : hAt (profRows n17Partner, profCols n17Partner) 3 = 0 ∧
    hAt (profRows n17Partner, profCols n17Partner) 6 = 0 ∧
    hAt (profRows n17Partner, profCols n17Partner) 12 = 0 ∧
    hAt (profRows n17Partner, profCols n17Partner) 15 = 0 := by
  rw [n17Partner_rows, n17Partner_cols]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The cuts of the mate** at `3`, `6`, `15` and of its turn at `3`, `6`. -/
theorem n17Mate_cuts :
    IsCut (Prof.properPaddedInverse n17Mate) 3 ∧ IsCut (Prof.properPaddedInverse n17Mate) 6 ∧
    IsCut (Prof.properPaddedInverse n17Mate) 15 ∧
    IsCut (antiT (Prof.properPaddedInverse n17Mate)) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse n17Mate)) 6 := by
  obtain ⟨h3, h6, h12, h15⟩ := n17Mate_hAt'
  have c3 := n17_cut' n17Mate n17Mate_span 3 (by norm_num) (by norm_num) h3
  have c6 := n17_cut' n17Mate n17Mate_span 6 (by norm_num) (by norm_num) h6
  have c12 := n17_cut' n17Mate n17Mate_span 12 (by norm_num) (by norm_num) h12
  have c15 := n17_cut' n17Mate n17Mate_span 15 (by norm_num) (by norm_num) h15
  have e3 : Prof.span n17Mate + 1 - 3 = 15 := by rw [n17Mate_span]
  have e6 : Prof.span n17Mate + 1 - 6 = 12 := by rw [n17Mate_span]
  exact ⟨c3, c6, c15,
    isCut_antiT_of (Prof.properPaddedInverse n17Mate) (d := 3) (by rw [e3]; exact c15),
    isCut_antiT_of (Prof.properPaddedInverse n17Mate) (d := 6) (by rw [e6]; exact c12)⟩

/-- **The cuts of the partner** at `3`, `6`, `15` and of its turn at `3`, `6`. -/
theorem n17Partner_cuts :
    IsCut (Prof.properPaddedInverse n17Partner) 3 ∧ IsCut (Prof.properPaddedInverse n17Partner) 6 ∧
    IsCut (Prof.properPaddedInverse n17Partner) 15 ∧
    IsCut (antiT (Prof.properPaddedInverse n17Partner)) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse n17Partner)) 6 := by
  obtain ⟨h3, h6, h12, h15⟩ := n17Partner_hAt'
  have c3 := n17_cut' n17Partner n17Partner_span 3 (by norm_num) (by norm_num) h3
  have c6 := n17_cut' n17Partner n17Partner_span 6 (by norm_num) (by norm_num) h6
  have c12 := n17_cut' n17Partner n17Partner_span 12 (by norm_num) (by norm_num) h12
  have c15 := n17_cut' n17Partner n17Partner_span 15 (by norm_num) (by norm_num) h15
  have e3 : Prof.span n17Partner + 1 - 3 = 15 := by rw [n17Partner_span]
  have e6 : Prof.span n17Partner + 1 - 6 = 12 := by rw [n17Partner_span]
  exact ⟨c3, c6, c15,
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 3) (by rw [e3]; exact c15),
    isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 6) (by rw [e6]; exact c12)⟩

end SkewRestorationClock.Cell
