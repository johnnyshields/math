/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PropAdmissionClass
import SkewRestorationClock.Cell.PairP4W1

/-!
# `ClassifyAtSpan 7` is false

The connected skew diagrams `bE1`, `bE2` (eight cells, span `7`) have the same skew Schur function, and neither
is a translate of the other or of its half-turn.  `bE1` is the inner of a legal mark `bMark` of period `4` and
width `3`, so with the outer `bOuter` (two cells in a row) the chart `⟨bOuter, bMark⟩` is a proper legal
chart of pitch `4` with `p + w = 7`.  Hence `ClassifyAtSpan 7` fails: `bE2` is a connected diagram with the
Schur function of the inner that is not a translate of the inner or of its half-turn.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Windows SkewRestorationClock.Operators SkewRestorationClock.Ribbon

/-- The first diagram: rows `[1, 3]`, `[1, 2]`, `[0, 1]`, `[0]`. -/
def bE1Prof : Profile 3 where
  r := ![3, 2, 2, 1]
  g := ![1, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The second diagram: rows `[2, 3]`, `[0, 2]`, `[0, 1]`, `[0]`. -/
def bE2Prof : Profile 3 where
  r := ![2, 3, 2, 1]
  g := ![0, 1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem bE1_t : ∀ i j : Fin 4, bE1Prof.xi i - bE1Prof.zeta j =
    ![![3, 4, 6, 7], ![1, 2, 4, 5], ![-1, 0, 2, 3], ![-3, -2, 0, 1]] i j := by decide +kernel

theorem bE2_t : ∀ i j : Fin 4, bE2Prof.xi i - bE2Prof.zeta j =
    ![![2, 5, 6, 7], ![0, 3, 4, 5], ![-2, 1, 2, 3], ![-4, -1, 0, 1]] i j := by decide +kernel

/-- The two diagrams have the same skew Schur function. -/
theorem bE_schur : bE1Prof.schur = bE2Prof.schur := by
  unfold Profile.schur
  simp only [bE1_t, bE2_t]
  rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_succ_row_zero, Fin.succAbove]
  ring

/-- The inner of the chart. -/
def bE1 : Diagram := {(0,1),(0,2),(0,3),(1,1),(1,2),(2,0),(2,1),(3,0)}

/-- The competitor. -/
def bE2 : Diagram := {(0,2),(0,3),(1,0),(1,1),(1,2),(2,0),(2,1),(3,0)}

theorem bE1_norm : normalize bE1 = normalize bE1Prof.cells := by decide +kernel
theorem bE2_norm : normalize bE2 = normalize bE2Prof.cells := by decide +kernel

/-- The competitor has the Schur function of the inner. -/
theorem bE_cellSchur : cellSchur bE2 = cellSchur bE1 := by
  rw [← cellSchur_normalize bE2, ← cellSchur_normalize bE1, bE1_norm, bE2_norm, cellSchur_normalize,
    cellSchur_normalize, cellSchur_cells, cellSchur_cells, bE_schur]

theorem bE2_connected : IsConnectedSkew bE2 := by decide +kernel

/-- The legal mark of period `4` and width `3` on `bE1`. -/
def bMark : MarkedInner := ⟨bE1, {(2,0),(2,1),(3,0)}, (-2, 2), .d⟩

theorem bMark_legal : bMark.IsLegal := by decide +kernel
theorem bMark_period : bMark.period = ((4 : ℕ) : ℤ) := by decide +kernel
theorem bMark_width : bMark.width = 3 := by decide +kernel

/-- The outer: two cells in a row. -/
def bOuter : Diagram := {(0,0),(0,1)}

/-- The chart. -/
def bChart : Chart := ⟨bOuter, bMark⟩

theorem bChart_properLegal : IsProperLegalOfPitch bChart 4 := by
  refine ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, bMark_legal⟩, ?_⟩
  exact bMark_period

theorem bE2_not_translate : ¬ ∃ u, bE2 = translate u bE1 := by
  rintro ⟨u, hu⟩
  have h := congrArg normalize hu
  rw [normalize_translate (by decide +kernel)] at h
  revert h
  decide +kernel

theorem bE2_not_translate_rotate : ¬ ∃ u, bE2 = translate u (SkewGluing.rotate bE1) := by
  rintro ⟨u, hu⟩
  have h := congrArg normalize hu
  rw [normalize_translate (by decide +kernel)] at h
  revert h
  decide +kernel

/-- **`ClassifyAtSpan 7` is false.** -/
theorem not_classifyAtSpan_seven : ¬ ClassifyAtSpan 7 := by
  intro h
  have := h bChart 4 bChart_properLegal (by
    show 4 + bMark.width = 7
    rw [bMark_width]) (by
    show 0 < bMark.width
    rw [bMark_width]; norm_num) bE2 bE2_connected bE_cellSchur
  rcases this with hu | hu
  · exact bE2_not_translate hu
  · exact bE2_not_translate_rotate hu

end SkewRestorationClock.Cell
