/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstChart
import SkewRestorationClock.Operators.Tied2UnitEnd
import SkewRestorationClock.Operators.Tied2RotStarts
import SkewRestorationClock.Operators.TiedCuts
import SkewRestorationClock.Operators.Tied2Hsep
import SkewRestorationClock.Operators.ConjBoards

/-!
# Non-vacuity of the unit branch of `RibbonSelIncl` with the unit in the plain read

Formalizes the hypotheses of `ribbonSelIncl_unit_flip` (`lem:include`, `lem:unique-end`) at a chart with
no positive signature at its internal head: the outer domino on a legal inner of period `2` and width
`1`, with parent a ribbon of five cells (`uflProfile`: rows `1, 2, 2`, overlaps minus one `0, 0`),
`M = 2`, internal head `t = 1` (the window `[2, 3]`).

The selected columns and rows are both `{2, 4}`.  The head has a cut at `3` in both readings, so both
corners vanish and there is no positive signature in either reading (`ufl_nopos`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- The marked inner: three cells, a one-cell mark of displacement `(-1, 1)`, case (c). -/
def uflMark : MarkedInner :=
  ⟨{(0, 4), (1, 3), (1, 4)}, {(1, 3)}, (-1, 1), AttachCase.c⟩

/-- The outer domino on `uflMark`. -/
def uflChart : Chart := ⟨domino, uflMark⟩

theorem uflChart_isProperLegalOfPitch : IsProperLegalOfPitch uflChart 2 := by
  refine ⟨?_, by decide +kernel⟩
  unfold Chart.IsProperLegal
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (by decide +kernel : MarkedInner.IsLegal uflMark)

theorem uflChart_numbers :
    span uflChart.D = 2 ∧ uflChart.ω.width = 1 ∧ uflChart.period = 2 ∧
      span uflChart.parent = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The profile of the source: row lengths `1, 2, 2`, overlaps minus one `0, 0`. -/
def uflProfile : Profile 2 where
  r := ![1, 2, 2]
  g := ![0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem uflProfile_span : Prof.span uflProfile = 5 := by decide +kernel

theorem uflChart_parent : uflChart.parent = translate (-1, 1) uflProfile.cells := by
  decide +kernel

theorem uflChart_isChartOf : uflChart.IsChartOf uflChart.parent := ⟨(0, 0), by decide +kernel⟩

theorem uflChart_isRibbon : SkewRestorationClock.Ribbon.IsRibbon uflChart.D := by
  unfold SkewRestorationClock.Ribbon.IsRibbon
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem ufl_natC : natC uflProfile = {2, 4} := by decide +kernel

theorem ufl_natR : natR uflProfile = {2, 4} := by decide +kernel

theorem ufl_cuts :
    (IsCut (Prof.properPaddedInverse uflProfile) 3 ∧
        IsCut (antiT (Prof.properPaddedInverse uflProfile)) 3) := by
  have := (four_cuts_of_heights uflProfile uflProfile rfl rfl (q := 3) (by omega)
    (by rw [uflProfile_span]; omega) (by decide +kernel)
    (by rw [uflProfile_span]; decide +kernel)).1
  exact this

/-- **The corners of the head block at `t = 1` vanish in both readings.** -/
theorem ufl_nosp (w : ℕ) (hw : w = 1) :
    blk (Prof.properPaddedInverse uflProfile) (1 * 2) (1 * 2) (w + 1) 0 (Fin.last w) = 0 ∧
      blk (antiT (Prof.properPaddedInverse uflProfile)) (1 * 2) (1 * 2) (w + 1) 0 (Fin.last w) =
        0 := by
  subst hw
  exact ⟨blk_corner_zero_of_cut _ ufl_cuts.1 (by omega) (by omega),
    blk_corner_zero_of_cut _ ufl_cuts.2 (by omega) (by omega)⟩

/-- **No positive signature** at the head, in either reading. -/
theorem ufl_nopos (w : ℕ) (hw : w = 1) :
    ¬ HasPosSig (Prof.properPaddedInverse uflProfile) (1 * 2) w ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse uflProfile)) (1 * 2) w := by
  subst hw
  have h := ufl_nosp 1 rfl
  refine ⟨fun ⟨d, hd0, hdw, hrs⟩ => ?_, fun ⟨d, hd0, hdw, hrs⟩ => ?_⟩
  · have : d = 1 := by omega
    subst this
    exact hrs.2 h.1
  · have : d = 1 := by omega
    subst this
    exact hrs.2 h.2

end SkewRestorationClock.Operators
