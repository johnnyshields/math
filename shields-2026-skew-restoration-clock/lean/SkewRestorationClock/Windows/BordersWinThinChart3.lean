/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinThinBranchA
import SkewRestorationClock.Windows.BordersWinCornerFlags
import SkewRestorationClock.Domino.ThinBranchA
import SkewRestorationClock.Strip.WordsPairsNew

/-!
# `NonribbonThinLower` at a chart of width `2` and pitch `4` over the outer `(2, 2, 1, 1, 1)`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`, `lem:enter`).

The chart `(markP4W2, thinOuter3)`: the mark `markP4W2` (period `4`, width `2`, so `p > w + 1`) over
the straight shape `(2, 2, 1, 1, 1)`, a nonribbon outer of span `6` whose only thin head is `3`
(a different heights pattern from `thinOuter`).  The parent has span `26`; `thinComp3` is its
profile.  At the window `12 = 3 · 4` the flags have the column `12` first and the row `14` last,
with no other column after `12` and no other row before `14` in the window `[12, 14]`, so the
source corner is nonzero (`corner_ne_zero_of_flags`), and `thinLower_of_source_corners` gives the
two conjuncts of `NonribbonThinLower` for every connected `H` with the Schur function of the parent.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock Matrix PowerSeries

/-- The outer `(2, 2, 1, 1, 1)`. -/
def thinOuter3 : Diagram := skewOf [2, 2, 1, 1, 1] []

def thinComp3 : Profile 14 where
  r := ![2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2]
  g := ![0, 0, 2, 1, 2, 2, 0, 2, 0, 2, 0, 2, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem thinOuter3_connected : IsConnectedSkew thinOuter3 := by decide +kernel
theorem thinOuter3_span : span thinOuter3 = 5 + 1 := by decide +kernel

theorem thinComp3_span : Prof.span thinComp3 = 26 := by decide +kernel
theorem thinComp3_rows :
    profRows thinComp3 = {2, 3, 6, 7, 10, 11, 14, 15, 18, 19, 20, 22, 23, 24} := by decide +kernel
theorem thinComp3_cols :
    profCols thinComp3 = {1, 3, 4, 7, 8, 11, 12, 15, 16, 17, 19, 20, 23, 24} := by decide +kernel

set_option maxRecDepth 100000 in
theorem thinComp3_composite :
    normalize thinComp3.cells = normalize ((Chart.mk thinOuter3 markP4W2).parent) := by
  decide +kernel

theorem thinChart3_proper : IsProperLegalOfPitch (Chart.mk thinOuter3 markP4W2) 4 := by
  refine ⟨⟨thinOuter3_connected, by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel⟩

theorem thinChart3_width : (Chart.mk thinOuter3 markP4W2).ω.width = 2 := by decide +kernel

theorem thinOuter3_thinAt : ThinAt thinOuter3 3 := by
  have hc := thinOuter3_connected
  have hs := thinOuter3_span
  unfold ThinAt
  rw [hs]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [heightB_eq hc (by rw [hs]; norm_num)]; decide +kernel)

theorem thinOuter3_thinAt_cases {j : ℕ} (hj1 : 1 ≤ j) (hj : j < 5 + 1) (h : ThinAt thinOuter3 j) :
    j = 3 := by
  unfold ThinAt at h
  have e : ∀ k, k < 6 → heightB thinOuter3 k = highEnd thinOuter3 k - lowEnd thinOuter3 k + 1 :=
    fun k hk => heightB_eq thinOuter3_connected (by rw [thinOuter3_span]; exact hk)
  rw [thinOuter3_span] at h
  obtain ⟨a, b, c, d⟩ := h
  have key : ∀ j, j < 6 → 1 ≤ j →
      (highEnd thinOuter3 (j - 1) - lowEnd thinOuter3 (j - 1) + 1 = 1 ∧
        highEnd thinOuter3 j - lowEnd thinOuter3 j + 1 = 1 ∧
        highEnd thinOuter3 (6 - j) - lowEnd thinOuter3 (6 - j) + 1 = 1 ∧
        highEnd thinOuter3 (6 - j - 1) - lowEnd thinOuter3 (6 - j - 1) + 1 = 1) →
      j = 3 := by decide +kernel
  refine key j (by omega) hj1 ⟨?_, ?_, ?_, ?_⟩
  · rw [← e _ (by omega)]; exact a
  · rw [← e _ (by omega)]; exact b
  · rw [← e _ (by omega)]; exact c
  · rw [← e _ (by omega)]; exact d

theorem thinOuter3_not_ribbon : ¬ IsRibbon thinOuter3 := by
  intro h
  have key : ∀ k, k < 6 → highEnd thinOuter3 k - lowEnd thinOuter3 k + 1 = 1 := by
    intro k hk
    rw [← heightB_eq thinOuter3_connected (by rw [thinOuter3_span]; exact hk)]
    exact h.2 k (by rw [thinOuter3_span]; exact hk)
  revert key
  decide +kernel

/-- The proper board of `thinComp3` has the cuts at the window `12` (from the heights of the
source word at the thin head `3`). -/
theorem thinComp3_corner_twelve :
    blk (Prof.properPaddedInverse thinComp3) 12 12 (2 + 1) 0 (Fin.last 2) ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_translate_of_normalize_eq thinComp3_composite.symm
  have hχ := thinChart3_proper
  have hF : (Chart.mk thinOuter3 markP4W2).IsChartOf (Chart.mk thinOuter3 markP4W2).parent :=
    ⟨0, SkewGluing.translate_zero.symm⟩
  obtain ⟨hsp, hA, hB, hC, hD, hE, hF'⟩ := thin_heights hχ hF thinComp3 u hu
    (M' := 5) thinOuter3_span (j := 3) (by norm_num) (by norm_num) thinOuter3_thinAt
  obtain ⟨-, ⟨c1, c2, -, -⟩, -⟩ :=
    head_cuts_of_local_heights thinComp3 thinComp3 rfl (M := 6) (p := 4) (w := 2) (by norm_num)
      hsp (i := 3) (by norm_num) (fun _ => hC) hD (fun _ => hE) hF'
  refine corner_ne_zero_of_flags thinComp3 (by rw [thinComp3_span]; norm_num)
    (by simpa using c1) (by simpa using c2) ?_ ?_ ?_ ?_
  · rw [thinComp3_cols]; decide
  · intro k h1 h2
    have : k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl <;> (rw [thinComp3_cols]; decide)
  · rw [thinComp3_rows]; decide
  · intro k h1
    have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> (rw [thinComp3_rows]; decide)

/-- **`NonribbonThinLower` at the chart `(markP4W2, thinOuter3)`**: every connected `H` with the
Schur function of the parent, every profile of `H`, the thin head `3`. -/
theorem thinComp3_nonribbonThinLower_chart :
    ∀ (H : Diagram), IsConnectedSkew H →
      cellSchur H = cellSchur (Chart.mk thinOuter3 markP4W2).parent →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
      ∀ {M' : ℕ}, span (Chart.mk thinOuter3 markP4W2).D = M' + 1 →
      ∀ j, 1 ≤ j → j < M' + 1 → ThinAt (Chart.mk thinOuter3 markP4W2).D j →
        EnterDeviationLower (m := Prof.span PH)
            (w := (Chart.mk thinOuter3 markP4W2).ω.width) (s := j * 4)
            (Prof.properPaddedInverse PH) ∧
          EnterDeviationLower (m := Prof.span PH)
            (w := (Chart.mk thinOuter3 markP4W2).ω.width) (s := (M' + 1 - j) * 4)
            (antiT (Prof.properPaddedInverse PH)) := by
  intro H hH hS r PH v hHeq M' hM' j hj1 hjM hth
  have hM'5 : M' = 5 := by
    have : span (Chart.mk thinOuter3 markP4W2).D = 5 + 1 := thinOuter3_span
    omega
  subst hM'5
  obtain ⟨u, hu⟩ := exists_translate_of_normalize_eq thinComp3_composite.symm
  have hSch : thinComp3.schur = PH.schur := by
    have h1 : cellSchur (Chart.mk thinOuter3 markP4W2).parent = thinComp3.schur := by
      rw [hu, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  have hF : (Chart.mk thinOuter3 markP4W2).IsChartOf (Chart.mk thinOuter3 markP4W2).parent :=
    ⟨0, SkewGluing.translate_zero.symm⟩
  have hw0 : 0 < (Chart.mk thinOuter3 markP4W2).ω.width := by rw [thinChart3_width]; norm_num
  obtain rfl := thinOuter3_thinAt_cases hj1 hjM hth
  exact Domino.thinLower_of_source_corners thinChart3_proper hF thinComp3 u hu PH hSch
    (by rfl) (by norm_num) (by norm_num) hth hw0
    (Or.inl (by rw [thinChart3_width]; exact thinComp3_corner_twelve))

end SkewRestorationClock.Windows
