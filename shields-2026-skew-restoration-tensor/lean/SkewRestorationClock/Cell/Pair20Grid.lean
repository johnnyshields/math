/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20Grid.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cell.Pair20Link
import SkewRestorationClock.Grid.LargeOnGridComposite

/-!
# The `N = 20` pair on the grid

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

The cell diagrams of `pairSrc` and `pairMate` are exactly the composites of the translated mark
`pairMark' = pairMark.translate (4, 15)` with the outers `srcOuter` and `matOuter` (the same
translation for both).  Orientation: `Profile.cells` of these profiles is the composite diagram
itself, with no transpose; the transposed reading `chartFigureInner ∘ (3,3,2,1)/(1)` of
`Pair20Schur` is the transpose-dual statement.

* `pairSrc_cells`, `pairMate_cells`: `hcells` for `largeOnGrid_of_gridBase`;
* `pairSrc_gridBase`: `GridBase` of the translated source composite;
* `pair_largeOnGrid`: every positive component of the mate of span at least `3` is on the grid
  (starts at `a p`, ends at `(a + l) p + 2`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Strip SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Grid

/-- The mark of the pair, translated so that its composites are the cell diagrams of the
profiles. -/
def pairMark' : MarkedInner := pairMark.translate (4, 15)

theorem pairMark'_legal : pairMark'.IsLegal := MarkedInner.isLegal_translate _ pairMark_legal

theorem pairMark'_period : pairMark'.period = ((3 : ℕ) : ℤ) := by
  rw [pairMark', MarkedInner.period_translate]; exact pairMark_period

theorem pairMark'_width : pairMark'.width = 2 := by
  rw [pairMark', MarkedInner.width_translate]; exact pairMark_width

theorem pairSrc_cells : pairSrc.cells = pairMark'.compose srcOuter := by
  rw [pairMark', MarkedInner.compose_translate]; decide +kernel

theorem pairMate_cells : pairMate.cells = pairMark'.compose matOuter := by
  rw [pairMark', MarkedInner.compose_translate]; decide +kernel

/-- `GridBase` of the source composite. -/
theorem pairSrc_gridBase : GridBase (pairMark'.compose srcOuter) 3 pairMark'.width 6 := by
  rw [pairMark', MarkedInner.compose_translate]
  intro k hk1 hk2 hk3
  have hc := pairMark_legal.isConnectedSkew_compose srcOuter_connected
  have hsp := (src_words).1
  rw [heightB_translate hc _ (by omega)] at hk3
  have := src_gridBase k hk1 hk2 hk3
  rw [MarkedInner.width_translate]; exact this

/-- `GridBase` of the mate composite. -/
theorem pairMate_gridBase : GridBase (pairMark'.compose matOuter) 3 pairMark'.width 6 := by
  rw [pairMark', MarkedInner.compose_translate]
  intro k hk1 hk2 hk3
  have hc := pairMark_legal.isConnectedSkew_compose matOuter_connected
  have hsp := (mat_words).1
  rw [heightB_translate hc _ (by omega)] at hk3
  have := mat_gridBase k hk1 hk2 hk3
  rw [MarkedInner.width_translate]; exact this

/-- **Every positive component of the mate of span at least `3` is on the grid `p = 3`,
`w = 2`.** -/
theorem pair_largeOnGrid : LargeOnGrid pairMate 3 2 :=
  largeOnGrid_of_gridBase (P₁ := pairSrc) (ω := pairMark') pairMark'_legal pairMark'_period
    pairMark'_width srcOuter_connected (by decide +kernel) pairSrc_cells (by norm_num)
    (by norm_num) pairSchur (pair_properDet_eq pairSchur) srcOuter_span pairSrc_gridBase

/-- **The two identifications of the pair.**  The transpose of the case-(b) composite
`pairMark ∘ srcOuter` is, up to translation, the chart-figure composite
`chartFigureInner ∘ pairOuter` of `Pair20Schur` (and likewise for the mate). -/
theorem pairSrc_transpose_composites :
    normalize (transpose (pairMark.compose srcOuter)) =
      normalize (chartFigureInner.compose pairOuter.cells) := by
  decide +kernel

theorem pairMate_transpose_composites :
    normalize (transpose (pairMark.compose matOuter)) =
      normalize (chartFigureInner.compose pairOuter'.cells) := by
  decide +kernel

end SkewRestorationClock.Cell
