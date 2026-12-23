/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/L2Layout.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Windows.BordersWinL2Windows
import SkewRestorationClock.Grid.CalibrationBounds
import SkewRestorationClock.Strip.Band

/-!
# The layout facts of the calibration at the `l2` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`) at the pair `l2Mate`, `l2Src` of `Windows/BordersWinL2Pair`: `p = 3`, `w = 2`,
`M = 5`, span `17`, the mate component `[3, 11]` of coarse span `t = 2` at `a = 1`.

With `l2Large a l := a = 1 ∧ l = 2` the layout hypotheses of `lem_calibration_final''` hold:
`l2_hmax` (the first occurrence of the maximum prime opens the large interval), `l2_hcutH` (cuts at
`3` and `12`) and `l2_hfree` (cuts at the free heads `0`, `4`, `5`), by the heights of the mate
(`isCut_properPadded_generic`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Strip

/-- The large intervals of the forward read of the `l2` mate: `[3, 11]`, `a = 1`, `l = 2`. -/
def l2Large (a l : ℕ) : Prop := a = 1 ∧ l = 2

theorem l2_cut_of_height {d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ 17)
    (hh : heightB l2Mate.cells (d - 1) = 1) : IsCut (Prof.properPaddedInverse l2Mate) d :=
  isCut_properPadded_generic l2Mate hd1 (by rw [l2Mate_span]; exact hd) hh

theorem l2_cut_3 : IsCut (Prof.properPaddedInverse l2Mate) 3 :=
  l2_cut_of_height (by norm_num) (by norm_num) (by decide +kernel)

theorem l2_cut_12 : IsCut (Prof.properPaddedInverse l2Mate) 12 :=
  l2_cut_of_height (by norm_num) (by norm_num) (by decide +kernel)

theorem l2_cut_15 : IsCut (Prof.properPaddedInverse l2Mate) 15 :=
  l2_cut_of_height (by norm_num) (by norm_num) (by decide +kernel)

theorem l2_cut_18 : IsCut (Prof.properPaddedInverse l2Mate) 18 := by
  have : (18 : ℕ) = Prof.span l2Mate + 1 := by rw [l2Mate_span]
  rw [this]
  exact isCut_top _

theorem l2_hcutH : ∀ a l, l2Large a l → IsCut (Prof.properPaddedInverse l2Mate) (a * 3) ∧
    IsCut (Prof.properPaddedInverse l2Mate) (a * 3 + (l * 3 + 2 + 1)) := by
  rintro a l ⟨rfl, rfl⟩
  exact ⟨l2_cut_3, l2_cut_12⟩

theorem l2_hfree : FreeHeadCuts (Prof.properPaddedInverse l2Mate) 3 2 5
    (fun i => ∃ a l, l2Large a l ∧ a ≤ i ∧ i ≤ a + l) := by
  intro i hi hnot
  have hcases : i = 0 ∨ i = 4 ∨ i = 5 := by
    by_contra h
    push_neg at h
    apply hnot
    refine ⟨1, 2, ⟨rfl, rfl⟩, ?_, ?_⟩ <;> omega
  rcases hcases with rfl | rfl | rfl
  · exact ⟨isCut_zero _, l2_cut_3⟩
  · exact ⟨l2_cut_12, l2_cut_15⟩
  · exact ⟨l2_cut_15, l2_cut_18⟩

/-- **The first occurrence of the maximum prime of any `Setting` at the pair opens at `3`.** -/
theorem l2_a_one {f : Lambda} (S : Setting 3 2 8 f l2Src l2Mate)
    (h : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 3) : S.O₂.a 1 = 3 := by
  obtain ⟨i, hi, hai⟩ := h
  have hr := l2_mate_occ_r S.O₂
  have hi0 : i = 0 := by omega
  subst hi0
  exact hai

theorem l2_hmax {f : Lambda} (S : Setting 3 2 8 f l2Src l2Mate)
    (h : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 3) : ∃ a, a * 3 = S.O₂.a 1 ∧ l2Large a 2 :=
  ⟨1, by rw [l2_a_one S h], rfl, rfl⟩

end SkewRestorationClock.Grid
