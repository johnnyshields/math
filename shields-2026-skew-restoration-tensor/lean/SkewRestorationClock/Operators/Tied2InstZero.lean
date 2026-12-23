/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2InstZero.lean (non-vacuity witness of the nonspanning branch (zeroChart))
import SkewRestorationClock.Operators.Tied2InstChart
import SkewRestorationClock.Operators.Tied2UnitEnd
import SkewRestorationClock.Operators.Tied2RotStarts
import SkewRestorationClock.Operators.TiedCuts
import SkewRestorationClock.Operators.Tied2Hsep
import SkewRestorationClock.Operators.ConjBoards

/-!
# Non-vacuity of the zero-row branch of `RibbonSelIncl`

Formalizes the hypotheses of `ribbonSelIncl_noPosSig_even_branch` (`lem:include`) at a chart with no
positive signature at its internal head and an even unit count: the outer domino on a legal inner of
period `2` and width `1`, with parent a column of five cells (`zeroProfile`: five rows of length `1`),
`M = 2`, internal head `t = 1` (the window `[2, 3]`).

The selected columns and rows are both `{1, 2, 3, 4}`.  The head has a cut at `3` in both readings, so
both corners vanish and there is no positive signature in either reading (`zero_nopos`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

/-- The marked inner: a column of three cells, a one-cell mark of displacement `(-2, 0)`, case (b). -/
def zeroMark : MarkedInner :=
  ⟨{(0, 4), (1, 4), (2, 4)}, {(2, 4)}, (-2, 0), AttachCase.b⟩

/-- The outer domino on `zeroMark`. -/
def zeroChart : Chart := ⟨domino, zeroMark⟩

theorem zeroChart_isProperLegalOfPitch : IsProperLegalOfPitch zeroChart 2 := by
  refine ⟨?_, by decide +kernel⟩
  unfold Chart.IsProperLegal
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (by decide +kernel : MarkedInner.IsLegal zeroMark)

theorem zeroChart_numbers :
    span zeroChart.D = 2 ∧ zeroChart.ω.width = 1 ∧ zeroChart.period = 2 ∧
      span zeroChart.parent = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- The profile of the source: five rows of length `1`, overlaps minus one `0`. -/
def zeroProfile : Profile 4 where
  r := ![1, 1, 1, 1, 1]
  g := ![0, 0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem zeroProfile_span : Prof.span zeroProfile = 5 := by decide +kernel

theorem zeroChart_parent : zeroChart.parent = translate (-2, 0) zeroProfile.cells := by
  decide +kernel

theorem zeroChart_isChartOf : zeroChart.IsChartOf zeroChart.parent := ⟨(0, 0), by decide +kernel⟩

theorem zeroChart_isRibbon : SkewRestorationClock.Ribbon.IsRibbon zeroChart.D := by
  unfold SkewRestorationClock.Ribbon.IsRibbon
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem zero_natC : natC zeroProfile = {1, 2, 3, 4} := by decide +kernel

theorem zero_natR : natR zeroProfile = {1, 2, 3, 4} := by decide +kernel

theorem zero_cuts :
    (IsCut (Prof.properPaddedInverse zeroProfile) 3 ∧
        IsCut (antiT (Prof.properPaddedInverse zeroProfile)) 3) := by
  have := (four_cuts_of_heights zeroProfile zeroProfile rfl rfl (q := 3) (by omega)
    (by rw [zeroProfile_span]; omega) (by decide +kernel)
    (by rw [zeroProfile_span]; decide +kernel)).1
  exact this

/-- **The corners of the head block at `t = 1` vanish in both readings.** -/
theorem zero_nosp (w : ℕ) (hw : w = 1) :
    blk (Prof.properPaddedInverse zeroProfile) (1 * 2) (1 * 2) (w + 1) 0 (Fin.last w) = 0 ∧
      blk (antiT (Prof.properPaddedInverse zeroProfile)) (1 * 2) (1 * 2) (w + 1) 0 (Fin.last w) =
        0 := by
  subst hw
  exact ⟨blk_corner_zero_of_cut _ zero_cuts.1 (by omega) (by omega),
    blk_corner_zero_of_cut _ zero_cuts.2 (by omega) (by omega)⟩

/-- **No positive signature** at the head, in either reading. -/
theorem zero_nopos (w : ℕ) (hw : w = 1) :
    ¬ HasPosSig (Prof.properPaddedInverse zeroProfile) (1 * 2) w ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse zeroProfile)) (1 * 2) w := by
  subst hw
  have h := zero_nosp 1 rfl
  refine ⟨fun ⟨d, hd0, hdw, hrs⟩ => ?_, fun ⟨d, hd0, hdw, hrs⟩ => ?_⟩
  · have : d = 1 := by omega
    subst this
    exact hrs.2 h.1
  · have : d = 1 := by omega
    subst this
    exact hrs.2 h.2

end SkewRestorationClock.Operators
