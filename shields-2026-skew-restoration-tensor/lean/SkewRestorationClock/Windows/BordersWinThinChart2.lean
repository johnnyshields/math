/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinThinChart2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Windows.BordersWinThinBranchA
import SkewRestorationClock.Windows.BordersWinCornerFlags
import SkewRestorationClock.Probes.TrialWitness4

/-!
# `NonribbonThinLower` at the chart `(rowInnerFour, thinOuter)` for every Schur mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`, `lem:enter`).

The chart `(rowInnerFour, thinOuter)` has pitch `3`, width `1`, outer span `5` (the nonribbon
outer `(2, 2, 2, 1)/(1)` of `Grid/ThinChartExists`) and parent span `16`.  `thinComp2` is the
profile of its parent (proper columns `{3, 6, 12}`, rows `{4, 10, 13}`).  The thin heads are `1` and
`4`; at the windows `3` and `12` the flags have the column first and the row last, so the source
corners are nonzero (`corner_ne_zero_of_flags`), and `thin_branchA_chart` gives
`thinComp2_nonribbonThinLower_chart`, the statement of `NonribbonThinLower` for this chart and every
connected `H` with the Schur function of the parent.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock Matrix PowerSeries

def thinComp2 : Profile 3 where
  r := ![4, 7, 7, 4]
  g := ![1, 4, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem thinComp2_span : Prof.span thinComp2 = 16 := by decide +kernel
theorem thinComp2_rows : profRows thinComp2 = {4, 10, 13} := by decide +kernel
theorem thinComp2_cols : profCols thinComp2 = {3, 6, 12} := by decide +kernel

theorem thinComp2_composite :
    normalize thinComp2.cells = normalize ((Chart.mk thinOuter rowInnerFour).parent) := by
  decide +kernel

theorem thinChart2_proper : IsProperLegalOfPitch (Chart.mk thinOuter rowInnerFour) 3 :=
  ⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel, Probes.w4_legal⟩, Probes.w4_period⟩

theorem thinChart2_width : (Chart.mk thinOuter rowInnerFour).ω.width = 1 := Probes.w4_width

theorem thinComp2_height_one : heightB thinComp2.cells 1 = 1 := by decide +kernel
theorem thinComp2_height_two : heightB thinComp2.cells 2 = 1 := by decide +kernel
theorem thinComp2_height_four : heightB thinComp2.cells 4 = 1 := by decide +kernel
theorem thinComp2_height_eleven : heightB thinComp2.cells 11 = 1 := by decide +kernel
theorem thinComp2_height_thirteen : heightB thinComp2.cells 13 = 1 := by decide +kernel
theorem thinComp2_height_fourteen : heightB thinComp2.cells 14 = 1 := by decide +kernel

/-- The cuts of the proper board of `thinComp2` at the windows `3` and `12`. -/
theorem thinComp2_cuts :
    (IsCut (Prof.properPaddedInverse thinComp2) 3 ∧
      IsCut (Prof.properPaddedInverse thinComp2) (3 + (1 + 1))) ∧
    (IsCut (Prof.properPaddedInverse thinComp2) 12 ∧
      IsCut (Prof.properPaddedInverse thinComp2) (12 + (1 + 1))) := by
  have hsp := thinComp2_span
  obtain ⟨-, ⟨c3, c5, -, -⟩, -⟩ :=
    head_cuts_of_local_heights thinComp2 thinComp2 rfl (M := 5) (p := 3) (w := 1) (by norm_num)
      hsp (i := 1) (by norm_num) (fun _ => thinComp2_height_two) thinComp2_height_four
      (fun _ => thinComp2_height_thirteen) thinComp2_height_eleven
  obtain ⟨-, ⟨c12, c14, -, -⟩, -⟩ :=
    head_cuts_of_local_heights thinComp2 thinComp2 rfl (M := 5) (p := 3) (w := 1) (by norm_num)
      hsp (i := 4) (by norm_num) (fun _ => thinComp2_height_eleven) thinComp2_height_thirteen
      (fun _ => thinComp2_height_four) thinComp2_height_two
  exact ⟨⟨c3, by simpa using c5⟩, ⟨c12, by simpa using c14⟩⟩

theorem thinComp2_corner_three :
    blk (Prof.properPaddedInverse thinComp2) 3 3 (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  refine corner_ne_zero_of_flags thinComp2 (by rw [thinComp2_span]; norm_num)
    thinComp2_cuts.1.1 thinComp2_cuts.1.2 ?_ ?_ ?_ ?_
  · rw [thinComp2_cols]; decide
  · intro k h1 h2
    obtain rfl : k = 1 := by omega
    rw [thinComp2_cols]; decide
  · rw [thinComp2_rows]; decide
  · intro k h1
    obtain rfl : k = 0 := by omega
    rw [thinComp2_rows]; decide

theorem thinComp2_corner_twelve :
    blk (Prof.properPaddedInverse thinComp2) 12 12 (1 + 1) 0 (Fin.last 1) ≠ 0 := by
  refine corner_ne_zero_of_flags thinComp2 (by rw [thinComp2_span]; norm_num)
    thinComp2_cuts.2.1 thinComp2_cuts.2.2 ?_ ?_ ?_ ?_
  · rw [thinComp2_cols]; decide
  · intro k h1 h2
    obtain rfl : k = 1 := by omega
    rw [thinComp2_cols]; decide
  · rw [thinComp2_rows]; decide
  · intro k h1
    obtain rfl : k = 0 := by omega
    rw [thinComp2_rows]; decide

/-- **`NonribbonThinLower` at the chart `(rowInnerFour, thinOuter)`**: every connected `H` with the
Schur function of the parent, every profile of `H`, every thin head. -/
theorem thinComp2_nonribbonThinLower_chart :
    ∀ (H : Diagram), IsConnectedSkew H →
      cellSchur H = cellSchur (Chart.mk thinOuter rowInnerFour).parent →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      ∀ {M' : ℕ}, span (Chart.mk thinOuter rowInnerFour).D = M' + 1 →
      ∀ j, 1 ≤ j → j < M' + 1 → ThinAt (Chart.mk thinOuter rowInnerFour).D j →
        EnterDeviationLower (m := Prof.span PH)
            (w := (Chart.mk thinOuter rowInnerFour).ω.width) (s := j * 3)
            (Prof.properPaddedInverse PH) ∧
          EnterDeviationLower (m := Prof.span PH)
            (w := (Chart.mk thinOuter rowInnerFour).ω.width) (s := (M' + 1 - j) * 3)
            (antiT (Prof.properPaddedInverse PH)) := by
  intro H hH hS r PH v hHeq M' hM' j hj1 hjM hth
  have hD : span thinOuter = 5 := thinOuter_span
  have hM'4 : M' = 4 := by
    have : span (Chart.mk thinOuter rowInnerFour).D = 5 := hD
    omega
  subst hM'4
  obtain ⟨u, hu⟩ := Strip.exists_translate_of_normalize_eq thinComp2_composite.symm
  have hSch : thinComp2.schur = PH.schur := by
    have h1 : cellSchur (Chart.mk thinOuter rowInnerFour).parent = thinComp2.schur := by
      rw [hu, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  have hF : (Chart.mk thinOuter rowInnerFour).IsChartOf (Chart.mk thinOuter rowInnerFour).parent :=
    ⟨0, SkewGluing.translate_zero.symm⟩
  have hw0 : 0 < (Chart.mk thinOuter rowInnerFour).ω.width := by rw [thinChart2_width]; norm_num
  have hjc := thinOuter_thinAt_cases hj1 hjM hth
  rcases hjc with rfl | rfl
  · exact thin_branchA_chart thinChart2_proper hF thinComp2 u hu hM' (by norm_num) (by norm_num) hth
      hw0 (by rw [thinChart2_width]; exact thinComp2_corner_three) PH hSch
  · exact thin_branchA_chart thinChart2_proper hF thinComp2 u hu hM' (by norm_num) (by norm_num) hth
      hw0 (by rw [thinChart2_width]; exact thinComp2_corner_twelve) PH hSch

end SkewRestorationClock.Windows
