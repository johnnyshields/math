/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstChart
import SkewRestorationClock.Operators.Tied2UnitEnd

/-!
# A chart whose internal head has a signature of span `2` in both source reads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `lem:tied`): the case of `LargestOnce` in which both source reads carry a
signature of the largest span `d` with different corners.

`twoChart` is the outer domino on a legal marked inner of period `6` and width `5` (an inner of `16`
cells with a six-cell mark of displacement `(-3, 3)`, case (c)); its parent has `26` cells and span
`17 = 2 · 6 + 5`.  `twoProfile` is the profile of the parent (rows `2, 2, 2, 4, 4, 2, 4, 4, 2`, overlaps
minus one `0, 1, 1, 2, 1, 1, 2, 1`); its selected columns and rows are `{1, 3, 6, 7, 9, 12, 13, 15}` and
`{2, 5, 7, 8, 11, 13, 14, 15}`.  At the internal head `t = 1` (the window `[6, 11]`) the plain read has the
positive component `[0, 2]` with columns `{0, 1}`, rows `{1, 2}`, and the trailing component `[3, 5]` with
column `{3}`, row `{5}`; the turned read has the signature `[0, 2]` with column `{0}`, row `{2}`.  The
two corners are `1 / (h_2 - h_1^2)` and `1 / h_2` up to sign.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- The marked inner: sixteen cells, a six-cell mark of displacement `(-3, 3)`, case (c). -/
def twoMark : MarkedInner :=
  ⟨{(3, 12), (3, 13), (4, 11), (4, 12), (5, 11), (5, 12), (6, 9), (6, 10), (6, 11), (6, 12), (7, 8),
      (7, 9), (7, 10), (7, 11), (8, 8), (8, 9)},
    {(6, 9), (6, 10), (7, 8), (7, 9), (8, 8), (8, 9)}, (-3, 3), AttachCase.c⟩

/-- The outer domino on `twoMark`. -/
def twoChart : Chart := ⟨domino, twoMark⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twoChart_isProperLegalOfPitch : IsProperLegalOfPitch twoChart 6 := by
  refine ⟨?_, by decide +kernel⟩
  unfold Chart.IsProperLegal
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (by decide +kernel : MarkedInner.IsLegal twoMark)

set_option maxRecDepth 100000 in
theorem twoChart_numbers :
    span twoChart.D = 2 ∧ twoChart.ω.width = 5 ∧ twoChart.period = 6 ∧
      span twoChart.parent = 17 ∧ twoChart.parent.card = 26 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The profile of the source. -/
def twoProfile : Profile 8 where
  r := ![2, 2, 2, 4, 4, 2, 4, 4, 2]
  g := ![0, 1, 1, 2, 1, 1, 2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem twoProfile_span : Prof.span twoProfile = 17 := by decide +kernel

set_option maxRecDepth 100000 in
theorem twoChart_parent : ∃ v : ℤ × ℤ, twoChart.parent = translate v twoProfile.cells := by
  refine ⟨(0, 0), ?_⟩
  decide +kernel

set_option maxRecDepth 100000 in
theorem twoChart_isRibbon : SkewRestorationClock.Ribbon.IsRibbon twoChart.D := by
  unfold SkewRestorationClock.Ribbon.IsRibbon
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem two_natC : natC twoProfile = {1, 3, 6, 7, 9, 12, 13, 15} := by decide +kernel

theorem two_natR : natR twoProfile = {2, 5, 7, 8, 11, 13, 14, 15} := by decide +kernel

end SkewRestorationClock.Operators
