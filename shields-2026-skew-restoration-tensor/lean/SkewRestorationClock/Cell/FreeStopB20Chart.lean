/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopB20Chart.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopChart
import SkewRestorationClock.Cell.FreeStopB20Source
import SkewRestorationClock.Grid.UpperCompositePair
import SkewRestorationClock.Cell.HeadLayoutP

/-!
# The `N = 20`b pair is a nonribbon chart source with free heads `0, 1, 5, 6`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

The chart `b20ChartP` of the source `b20Partner` has the outer `b20OuterP` (span `6`), whose height at `2`
is not `1` (`b20OuterP_height_two_ne`): the outer is not a ribbon (`b20ChartP_not_ribbon`).  The mate
`b20Mate` has the cuts of the free heads `0, 1, 5, 6` (the plain cuts at `3, 6, 15, 18`, the last two from
the turned cuts at `6, 3`), so `FreeHeadCuts` holds with the heads `2, 3, 4` covered
(`b20Mate_freeHeadCuts`), and `enterBoardData_of_chart_at` produces the board data at the first head
without a ribbon hypothesis (`b20_chart_boardData`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words PowerSeries Matrix

set_option synthInstance.maxHeartbeats 1000000

theorem b20OuterP_height_two_ne : heightB b20ChartP.D 2 ≠ 1 := by decide +kernel

theorem b20ChartP_not_ribbon : ¬ IsRibbon b20ChartP.D :=
  not_isRibbon_of_height (by rw [b20ChartP_span']; norm_num) b20OuterP_height_two_ne

/-- The mate board has the plain cuts at the ends of the heads `0, 1, 5, 6`. -/
theorem b20Mate_free_cuts (hm : Prof.span b20Mate = Prof.span b20Partner) :
    IsCut (b20LH hm) 3 ∧ IsCut (b20LH hm) 6 ∧ IsCut (b20LH hm) 15 ∧ IsCut (b20LH hm) 18 := by
  obtain ⟨c3, -, c6, c18, -, -, t6⟩ := b20Mate_cuts
  refine ⟨n17_cast_cut b20Mate hm c3, n17_cast_cut b20Mate hm c6, ?_, n17_cast_cut b20Mate hm c18⟩
  have t6' := n17_cast_cutT b20Mate hm t6
  have := isCut_antiT_of (antiT (b20LH hm)) (d := 15) (by
    have e : Prof.span b20Partner + 1 - 15 = 6 := by rw [b20Partner_span]
    rw [e]; exact t6')
  rwa [Operators.antiT_antiT] at this

/-- The heads covered by a large interval of the mate: `2, 3, 4`. -/
def b20Cov (i : ℕ) : Prop := ¬ (i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 6)

theorem b20_f0 : ¬ b20Cov 0 := fun h => h (Or.inl rfl)
theorem b20_f1 : ¬ b20Cov 1 := fun h => h (Or.inr (Or.inl rfl))
theorem b20_f5 : ¬ b20Cov (span b20ChartP.D - 1) := fun h => h (Or.inr (Or.inr (Or.inl (by
  rw [b20ChartP_span']))))
theorem b20_f6 : ¬ b20Cov (span b20ChartP.D) := fun h => h (Or.inr (Or.inr (Or.inr (by
  rw [b20ChartP_span']))))

/-- **`FreeHeadCuts` of the mate** with the heads `2, 3, 4` covered. -/
theorem b20Mate_freeHeadCuts (hm : Prof.span b20Mate = Prof.span b20Partner) :
    FreeHeadCuts (b20LH hm) 3 b20ChartP.ω.width (span b20ChartP.D)
      b20Cov := by
  obtain ⟨k3, k6, k15, k18⟩ := b20Mate_free_cuts hm
  have hw : b20ChartP.ω.width = 2 := b20ChartP_width'
  have hM : span b20ChartP.D = 6 := b20ChartP_span'
  intro i hi hn
  unfold b20Cov at hn
  rw [hw]
  have hi' : i = 0 ∨ i = 1 ∨ i = 5 ∨ i = 6 := by
    by_contra h; exact hn h
  rcases hi' with rfl | rfl | rfl | rfl
  · exact ⟨fun _ _ hk _ => absurd hk (Nat.not_lt_zero _), by simpa using k3⟩
  · exact ⟨by simpa using k3, by simpa using k6⟩
  · exact ⟨by simpa using k15, by simpa using k18⟩
  · exact ⟨by simpa using k18, by
      have : (6 * 3 + (2 + 1)) = Prof.span b20Partner + 1 := by rw [b20Partner_span]
      rw [this]; exact isCut_top _⟩

/-- **The board data at the first head of the nonribbon chart source `b20Partner`**, from `FreeHeadCuts`
of the mate: no ribbon hypothesis. -/
theorem b20_chart_boardData :
    ∃ D : EnterBoardData (Prof.span b20Partner) b20ChartP.ω.width (1 * 3),
      D.LF = Prof.properPaddedInverse b20Partner ∧ D.LH = b20LH b20Mate_span_eq :=
  enterBoardData_of_chart_at b20ChartP_proper b20Partner_chartOf b20Partner b20Mate 0
    SkewGluing.translate_zero.symm b20Schur.symm b20Mate_span_eq (p := 3)
    (b20Mate_freeHeadCuts b20Mate_span_eq) (j := 1) le_rfl (by rw [b20ChartP_span']; norm_num)
    b20_f0 b20_f1 b20_f5 b20_f6

end SkewRestorationClock.Cell
