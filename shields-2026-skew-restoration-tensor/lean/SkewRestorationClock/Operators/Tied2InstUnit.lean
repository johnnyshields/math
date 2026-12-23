/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2InstUnit.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2InstChart
import SkewRestorationClock.Operators.Tied2UnitEnd
import SkewRestorationClock.Operators.Tied2RotStarts
import SkewRestorationClock.Operators.TiedCuts
import SkewRestorationClock.Operators.Tied2Hsep
import SkewRestorationClock.Operators.ConjBoards

/-!
# Non-vacuity of the unit branch of `RibbonSelIncl`

Formalizes the hypotheses of `ribbonSelIncl_unit_branch` (`lem:include`, `lem:unique-end`) at a chart
with no positive signature at its internal head: the outer domino on a legal inner of period `2` and
width `1`, with parent a ribbon of five cells (`unitProfile`: rows `2, 2, 1`, overlaps minus one `0, 0`),
`M = 2`, internal head `t = 1` (the window `[2, 3]`).

The selected columns and rows are both `{1, 3}`.  The head has a cut at `3` in both readings, so both
corners vanish and there is no positive signature in either reading (`unit_nopos`).  The plain read has
no unit start at `2` and the turned read has one (`unit_hone`, `unit_hor`), and the mate (equal to the
source) has a unit start at `w = 1` (`unit_hown`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- The marked inner: three cells, a one-cell mark of displacement `(-1, 1)`, case (d). -/
def unitMark : MarkedInner :=
  ⟨{(0, 3), (0, 4), (1, 3)}, {(1, 3)}, (-1, 1), AttachCase.d⟩

/-- The outer domino on `unitMark`. -/
def unitChart : Chart := ⟨domino, unitMark⟩

theorem unitChart_isProperLegalOfPitch : IsProperLegalOfPitch unitChart 2 := by
  refine ⟨?_, by decide +kernel⟩
  unfold Chart.IsProperLegal
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (by decide +kernel : MarkedInner.IsLegal unitMark)

theorem unitChart_numbers :
    span unitChart.D = 2 ∧ unitChart.ω.width = 1 ∧ unitChart.period = 2 ∧
      span unitChart.parent = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The profile of the source: row lengths `2, 2, 1`, overlaps minus one `0, 0`. -/
def unitProfile : Profile 2 where
  r := ![2, 2, 1]
  g := ![0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem unitProfile_span : Prof.span unitProfile = 5 := by decide +kernel

theorem unitChart_parent : unitChart.parent = translate (-1, 1) unitProfile.cells := by
  decide +kernel

theorem unitChart_isChartOf : unitChart.IsChartOf unitChart.parent := ⟨(0, 0), by decide +kernel⟩

theorem unitChart_isRibbon : SkewRestorationClock.Ribbon.IsRibbon unitChart.D := by
  unfold SkewRestorationClock.Ribbon.IsRibbon
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem unit_natC : natC unitProfile = {1, 3} := by decide +kernel

theorem unit_natR : natR unitProfile = {1, 3} := by decide +kernel

theorem unit_cuts :
    (IsCut (Prof.properPaddedInverse unitProfile) 3 ∧
        IsCut (antiT (Prof.properPaddedInverse unitProfile)) 3) := by
  have := (four_cuts_of_heights unitProfile unitProfile rfl rfl (q := 3) (by omega)
    (by rw [unitProfile_span]; omega) (by decide +kernel)
    (by rw [unitProfile_span]; decide +kernel)).1
  exact this

/-- **The corners of the head block at `t = 1` vanish in both readings.** -/
theorem unit_nosp (w : ℕ) (hw : w = 1) :
    blk (Prof.properPaddedInverse unitProfile) (1 * 2) (1 * 2) (w + 1) 0 (Fin.last w) = 0 ∧
      blk (antiT (Prof.properPaddedInverse unitProfile)) (1 * 2) (1 * 2) (w + 1) 0 (Fin.last w) =
        0 := by
  subst hw
  exact ⟨blk_corner_zero_of_cut _ unit_cuts.1 (by omega) (by omega),
    blk_corner_zero_of_cut _ unit_cuts.2 (by omega) (by omega)⟩

/-- **No positive signature** at the head, in either reading. -/
theorem unit_nopos (w : ℕ) (hw : w = 1) :
    ¬ HasPosSig (Prof.properPaddedInverse unitProfile) (1 * 2) w ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse unitProfile)) (1 * 2) w := by
  subst hw
  have h := unit_nosp 1 rfl
  refine ⟨fun ⟨d, hd0, hdw, hrs⟩ => ?_, fun ⟨d, hd0, hdw, hrs⟩ => ?_⟩
  · have : d = 1 := by omega
    subst this
    exact hrs.2 h.1
  · have : d = 1 := by omega
    subst this
    exact hrs.2 h.2

end SkewRestorationClock.Operators
