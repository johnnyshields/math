/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstTwo

/-!
# A second chart whose internal head has a signature of span `2` in both source reads

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `lem:tied`): a second instance of the case of `LargestOnce` in which both
source reads carry a signature of the largest span `d` with different corners.

`twoBChart` is the outer domino on a legal marked inner of period `6` and width `5` (an inner of `16`
cells with a six-cell mark of displacement `(-3, 3)`, case (a)); its parent has `26` cells and span
`17 = 2 · 6 + 5`.  `twoBProfile` is the profile of the parent (rows `1, 1, 3, 4, 2, 4, 4, 2, 3, 2`,
overlaps minus one `0, 0, 2, 1, 1, 2, 1, 1, 1`); its selected columns and rows are
`{1, 3, 4, 6, 9, 10, 12, 15, 16}` and `{2, 4, 5, 8, 10, 11, 14, 15, 16}`.  Compared with `twoChart` the
roles of the reads are exchanged: the plain read has the one-column signature at the head `t = 1`, the
turned read the two-column one.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- The marked inner: sixteen cells, a six-cell mark of displacement `(-3, 3)`, case (a). -/
def twoBMark : MarkedInner :=
  ⟨{(3, 13), (4, 13), (5, 11), (5, 12), (5, 13), (6, 10), (6, 11), (6, 12), (6, 13), (7, 10), (7, 11),
      (8, 9), (8, 10), (8, 11), (9, 9), (9, 10)},
    {(6, 10), (7, 10), (8, 9), (8, 10), (9, 9), (9, 10)}, (-3, 3), AttachCase.a⟩

/-- The outer domino on `twoBMark`. -/
def twoBChart : Chart := ⟨domino, twoBMark⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twoBChart_isProperLegalOfPitch : IsProperLegalOfPitch twoBChart 6 := by
  refine ⟨?_, by decide +kernel⟩
  unfold Chart.IsProperLegal
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (by decide +kernel : MarkedInner.IsLegal twoBMark)

set_option maxRecDepth 100000 in
theorem twoBChart_numbers :
    span twoBChart.D = 2 ∧ twoBChart.ω.width = 5 ∧ twoBChart.period = 6 ∧
      span twoBChart.parent = 17 ∧ twoBChart.parent.card = 26 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The profile of the source. -/
def twoBProfile : Profile 9 where
  r := ![1, 1, 3, 4, 2, 4, 4, 2, 3, 2]
  g := ![0, 0, 2, 1, 1, 2, 1, 1, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem twoBProfile_span : Prof.span twoBProfile = 17 := by decide +kernel

set_option maxRecDepth 100000 in
theorem twoBChart_parent : twoBChart.parent = translate (0, 0) twoBProfile.cells := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem twoBChart_chartOf : twoBChart.IsChartOf twoBChart.parent :=
  ⟨(0, 0), by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem twoBChart_isRibbon : SkewRestorationClock.Ribbon.IsRibbon twoBChart.D := by
  unfold SkewRestorationClock.Ribbon.IsRibbon
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem twoB_natC : natC twoBProfile = {1, 3, 4, 6, 9, 10, 12, 15, 16} := by decide +kernel

theorem twoB_natR : natR twoBProfile = {2, 4, 5, 8, 10, 11, 14, 15, 16} := by decide +kernel

end SkewRestorationClock.Operators
