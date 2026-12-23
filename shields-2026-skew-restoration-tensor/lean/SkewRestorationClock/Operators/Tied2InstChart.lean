/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2InstChart.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.ChartVaries
import SkewRestorationClock.Operators.Tied2LemTiedB

/-!
# A tied chart: the source diagram of the smallest tied instance

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): non-vacuity of the hypotheses of `lem_tied_chart_final'`.

`tiedChart` is the outer domino on a legal marked inner of period `4` and width `3` (a nine-cell inner
with a three-cell mark of displacement `(-2, 2)`, case (c)); it is a proper legal chart of pitch `4` with
`M = 2`, and its parent diagram has `15` cells and span `11 = 2 · 4 + 3`.  `tiedProfile` is the profile
with the same cells (beta lists `ξ = (11, 10, 9, 7, 5, 3)`, `ζ = (10, 8, 6, 4, 2, 0)`), and
`tiedChart_parent` identifies the parent with a translate of its cells.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-- The marked inner: nine cells, a three-cell mark of displacement `(-2, 2)`. -/
def tiedMark : MarkedInner :=
  ⟨{(0, 10), (1, 9), (1, 10), (2, 8), (2, 9), (2, 10), (3, 7), (3, 8), (3, 9)},
    {(2, 8), (3, 7), (3, 8)}, (-2, 2), AttachCase.c⟩

/-- The outer domino on `tiedMark`. -/
def tiedChart : Chart := ⟨domino, tiedMark⟩

theorem tiedChart_isProperLegalOfPitch : IsProperLegalOfPitch tiedChart 4 := by
  refine ⟨?_, by decide +kernel⟩
  unfold Chart.IsProperLegal
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (by decide +kernel : MarkedInner.IsLegal tiedMark)

theorem tiedChart_numbers :
    span tiedChart.D = 2 ∧ tiedChart.ω.width = 3 ∧ tiedChart.period = 4 ∧
      span tiedChart.parent = 11 ∧ tiedChart.parent.card = 15 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The profile of the source: row lengths `1, 2, 3, 3, 3, 3`, overlaps `0, 1, 1, 1, 1`. -/
def tiedProfile : Profile 5 where
  r := ![1, 2, 3, 3, 3, 3]
  g := ![0, 1, 1, 1, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem tiedProfile_xi : (List.range 6).map (fun i => tiedProfile.xi (Fin.ofNat 6 i)) =
    [11, 10, 9, 7, 5, 3] := by decide +kernel

theorem tiedChart_parent : tiedChart.parent = translate (-2, 2) tiedProfile.cells := by
  decide +kernel

theorem tiedChart_isChartOf : tiedChart.IsChartOf tiedChart.parent := ⟨(0, 0), by decide +kernel⟩

theorem tiedChart_isRibbon : SkewRestorationClock.Ribbon.IsRibbon tiedChart.D := by
  unfold SkewRestorationClock.Ribbon.IsRibbon
  exact ⟨by decide +kernel, by decide +kernel⟩

end SkewRestorationClock.Operators
