/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ThinChartExists.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Grid.GridBaseCounterexample
import SkewRestorationClock.Probes.Split

/-!
# Nonribbon charts with a thin head exist

`NonribbonThinLower` (`Probes/ThinEnter`) is stated for the heads `j` of a nonribbon outer with
`ThinAt D j`: the diagonals `j - 1`, `j`, `M - j`, `M - j - 1` of `D` are single cells.  `ThinAt` is
a property of the outer alone.  `exists_nonribbon_thin_chart` gives a proper legal chart of pitch
`4`, the mark `rowFive` over the outer `(2, 2, 2, 1)/(1)` (closed heights `1, 1, 2, 1, 1`, span
`5`), whose outer is not a ribbon and has the thin head `j = 1`.  So the statement
`NonribbonThinLower` is not vacuous, and no `not_thinAt_of_nonribbon` holds.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon SkewRestorationClock.Strip

/-- The outer `(2, 2, 2, 1)/(1)`: heights `1, 1, 2, 1, 1`. -/
abbrev thinOuter : Diagram := skewOf [2, 2, 2, 1] [1]

theorem thinOuter_connected : IsConnectedSkew thinOuter := by decide +kernel

theorem thinOuter_span : span thinOuter = 5 := by decide +kernel

theorem thinOuter_not_ribbon : ¬ IsRibbon thinOuter := by
  intro h
  have h2 := h.2 2 (by rw [thinOuter_span]; norm_num)
  rw [heightB_eq thinOuter_connected (by rw [thinOuter_span]; norm_num)] at h2
  revert h2
  decide +kernel

theorem thinOuter_thinAt : ThinAt thinOuter 1 := by
  have hc := thinOuter_connected
  have hs := thinOuter_span
  unfold ThinAt
  rw [hs]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [heightB_zero]
  · rw [heightB_eq hc (by rw [hs]; norm_num)]; decide +kernel
  · rw [heightB_eq hc (by rw [hs]; norm_num)]; decide +kernel
  · rw [heightB_eq hc (by rw [hs]; norm_num)]; decide +kernel

/-- **A proper legal chart of pitch `4` with a nonribbon outer and a thin head.** -/
theorem exists_nonribbon_thin_chart :
    ∃ (D : Diagram) (ω : MarkedInner) (p j : ℕ),
      IsProperLegalOfPitch (Chart.mk D ω) p ∧ ¬ IsRibbon D ∧ 1 ≤ j ∧ j < span D ∧ ThinAt D j := by
  refine ⟨thinOuter, rowFive, 4, 1, ⟨⟨thinOuter_connected, by decide +kernel, by decide +kernel,
    rowFive_legal⟩, rowFive_period⟩, thinOuter_not_ribbon, le_rfl, by rw [thinOuter_span]; norm_num,
    thinOuter_thinAt⟩

end SkewRestorationClock.Grid
