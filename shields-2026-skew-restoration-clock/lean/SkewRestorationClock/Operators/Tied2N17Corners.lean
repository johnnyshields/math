/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2N17Head9

/-!
# The corners of the `N = 17` mate at the end windows vanish in both readings

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`, third case): the end windows `[3, 5]` and `[12, 14]` of the mate
`n17Partner` (board `n17LH hm`) are doubly nonspanning.

The proper board of the partner has a cut at `4` and at `13` (the flag height vanishes there).  A cut at
`d` with `a < d ≤ a + w` kills the corner entry `(a, a + w)` of the block at `a`
(`corner_zero_of_cut_between`).  Window `3`: the plain cut `4`, the turned cut `5` (from the plain cut at
`13`).  Window `12`: the plain cut `13`, the turned cut `14` (from the plain cut at `4`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Windows Matrix PowerSeries

/-- A cut at `d` with `a < d ≤ a + w` kills the corner of the block at `a`. -/
theorem corner_zero_of_cut_between {m a w d : ℕ} (hw : a + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (h : IsCut L d) (h1 : a < d)
    (h2 : d ≤ a + w) : Operators.blk L a a (w + 1) 0 (Fin.last w) = 0 := by
  rw [blk_apply_win L hw]
  have := h a (a + w) h1 h2
  unfold Operators.ext at this
  rw [dif_pos ⟨by omega, by omega⟩] at this
  simpa [winEmb] using this

theorem n17Partner_hAt_end : hAt (profRows n17Partner, profCols n17Partner) 4 = 0 ∧
    hAt (profRows n17Partner, profCols n17Partner) 13 = 0 := by
  rw [n17Partner_rows, n17Partner_cols]
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem n17Partner_cut4 : IsCut (Prof.properPaddedInverse n17Partner) 4 :=
  n17Partner_cut_of_hAt (by norm_num) (by norm_num) n17Partner_hAt_end.1

theorem n17Partner_cut13 : IsCut (Prof.properPaddedInverse n17Partner) 13 :=
  n17Partner_cut_of_hAt (by norm_num) (by norm_num) n17Partner_hAt_end.2

theorem n17PartnerT_cut5 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) 5 :=
  isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 5)
    (by rw [show Prof.span n17Partner + 1 - 5 = 13 by rw [n17Partner_span]]; exact n17Partner_cut13)

theorem n17PartnerT_cut14 : IsCut (antiT (Prof.properPaddedInverse n17Partner)) 14 :=
  isCut_antiT_of (Prof.properPaddedInverse n17Partner) (d := 14)
    (by rw [show Prof.span n17Partner + 1 - 14 = 4 by rw [n17Partner_span]]; exact n17Partner_cut4)

theorem n17Partner_zj (hm : Prof.span n17Partner = Prof.span n17Mate) :
    Operators.blk (n17LH hm) (1 * 3) (1 * 3) (2 + 1) 0 (Fin.last 2) = 0 := by
  rw [blk_castBoard]
  exact corner_zero_of_cut_between (d := 4) (by rw [n17Partner_span]; norm_num) n17Partner_cut4 (by norm_num)
    (by norm_num)

theorem n17Partner_zj' (hm : Prof.span n17Partner = Prof.span n17Mate) :
    Operators.blk (antiT (n17LH hm)) (1 * 3) (1 * 3) (2 + 1) 0 (Fin.last 2) = 0 := by
  rw [blk_antiT_castBoard]
  exact corner_zero_of_cut_between (d := 5) (by rw [n17Partner_span]; norm_num) n17PartnerT_cut5
    (by norm_num) (by norm_num)

theorem n17Partner_zk (hm : Prof.span n17Partner = Prof.span n17Mate) :
    Operators.blk (n17LH hm) ((3 + 1) * 3) ((3 + 1) * 3) (2 + 1) 0 (Fin.last 2) = 0 := by
  rw [blk_castBoard]
  exact corner_zero_of_cut_between (d := 13) (by rw [n17Partner_span]; norm_num) n17Partner_cut13
    (by norm_num) (by norm_num)

theorem n17Partner_zk' (hm : Prof.span n17Partner = Prof.span n17Mate) :
    Operators.blk (antiT (n17LH hm)) ((3 + 1) * 3) ((3 + 1) * 3) (2 + 1) 0 (Fin.last 2) = 0 := by
  rw [blk_antiT_castBoard]
  exact corner_zero_of_cut_between (d := 14) (by rw [n17Partner_span]; norm_num) n17PartnerT_cut14
    (by norm_num) (by norm_num)

end SkewRestorationClock.Cell
