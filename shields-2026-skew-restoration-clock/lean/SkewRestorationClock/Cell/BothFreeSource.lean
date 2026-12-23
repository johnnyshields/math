/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.OneStartN2
import SkewRestorationClock.Probes.LayoutTInstance

/-!
# A chart source with both end heads free and a cell between them

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): a source with `p = 4`, `w = 1`, `M = 5` (four internal heads).

`bfSrc` is the composite of the mark of `p4Src` (period `4`, width `1`) with the outer `bfOuter`, the
staircase `(1, 2, 3)` of six cells, of span `5` and heights `1, 1, 2, 1, 1`.  The source has `14` rows and
span `21`; its proper flags are
* rows `{1, 2, 4, 5, 6, 9, 10, 12, 13, 14, 17, 18, 20}`, columns `{1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 18, 20}`.

The only positive component of span at least `4` is `[8, 13]`, of span `p + w = 5`, which covers the
heads `2` and `3`: the heads `1` and `4` are free.  The source is its own Schur mate.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Windows SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Probes

/-- The straight shape `(3, 2, 1)`. -/
def bfInner : Profile 2 where
  r := ![3, 2, 1]
  g := ![1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The outer of the source: the half-turn of the transpose of `(3, 2, 1)`. -/
def bfOuter : Diagram := rotate (transpose bfInner.cells)

/-- The source, `14` rows. -/
def bfSrc : Profile 13 where
  r := ![1, 2, 2, 3, 2, 3, 3, 2, 3, 1, 1, 2, 1, 1]
  g := ![0, 0, 1, 0, 1, 2, 1, 1, 0, 0, 0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The mark of the chart: the mark of `p4Src`, translated. -/
def bfMark : MarkedInner := p4Mark'.translate (2, 2)

theorem bfMark_legal : bfMark.IsLegal := MarkedInner.isLegal_translate _ p4Mark'_legal

theorem bfMark_period : bfMark.period = ((4 : ℕ) : ℤ) := by
  rw [bfMark, MarkedInner.period_translate]; exact p4Mark'_period

theorem bfMark_width : bfMark.width = 1 := by
  rw [bfMark, MarkedInner.width_translate]; exact p4Mark'_width

theorem bfSrc_cells : bfSrc.cells = bfMark.compose bfOuter := by
  rw [bfMark, MarkedInner.compose_translate]; decide +kernel

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem bfOuter_data :
    IsConnectedSkew bfOuter ∧ 2 ≤ bfOuter.card ∧ 2 ≤ bfMark.E.card ∧ span bfOuter = 5 ∧
      heightB bfOuter 0 = 1 ∧ heightB bfOuter 1 = 1 ∧ heightB bfOuter 2 = 2 ∧
      heightB bfOuter 3 = 1 ∧ heightB bfOuter 4 = 1 := by
  rw [bfMark]
  decide +kernel

/-- The chart of `bfSrc`. -/
def bfChart : Chart := ⟨bfOuter, bfMark⟩

theorem bfChart_properLegal : IsProperLegalOfPitch bfChart 4 := by
  obtain ⟨h1, h2, h3, -⟩ := bfOuter_data
  exact ⟨⟨h1, h2, h3, bfMark_legal⟩, bfMark_period⟩

theorem bfChart_isChartOf : bfChart.IsChartOf bfSrc.cells :=
  ⟨0, by rw [translate_zero]; exact bfSrc_cells⟩

theorem bfSrc_span : Prof.span bfSrc = 21 := by decide +kernel
theorem bfSrc_rows : profRows bfSrc = {1, 2, 4, 5, 6, 9, 10, 12, 13, 14, 17, 18, 20} := by
  decide +kernel
theorem bfSrc_cols : profCols bfSrc = {1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 18, 20} := by
  decide +kernel

/-- The proper flags of the source. -/
def bfSrcFlags : Finset ℕ × Finset ℕ :=
  ({1, 2, 4, 5, 6, 9, 10, 12, 13, 14, 17, 18, 20}, {1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 18, 20})

theorem bfSrc_flags : (profRows bfSrc, profCols bfSrc) = bfSrcFlags := by
  rw [bfSrc_rows, bfSrc_cols]; rfl

theorem bfSrc_comp : IsPosComp (profRows bfSrc, profCols bfSrc) 8 13 := by
  rw [bfSrc_flags, isPosComp_iff_bdd]; decide +kernel

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
/-- **The positive components of span at least `4` of the source reduce to `[8, 13]`.** -/
theorem bfSrc_classify {A B : ℕ} (h : IsPosComp (profRows bfSrc, profCols bfSrc) A B)
    (hl : 4 ≤ B - A) : A = 8 ∧ B = 13 := by
  have hb := rows_lt_span bfSrc (posComp_b h).1
  rw [bfSrc_span] at hb
  rw [bfSrc_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 21, ∀ b < 21, (a < b ∧ hAt bfSrcFlags a = 0 ∧
      (∀ j < b, a ≤ j → 0 < hAt bfSrcFlags (j + 1)) ∧ hAt bfSrcFlags (b + 1) = 0) →
      4 ≤ b - a → a = 8 ∧ b = 13 := by
    decide +kernel
  have hA : A < 21 := by omega
  exact key A hA B hb h hl

theorem bfSrc_cells_unique (A B : ℕ) (h : IsPosComp (profRows bfSrc, profCols bfSrc) A B)
    (hl : 4 ≤ B - A) : B = A + (4 + 1) := by
  obtain ⟨rfl, rfl⟩ := bfSrc_classify h hl
  rfl

end SkewRestorationClock.Cell
