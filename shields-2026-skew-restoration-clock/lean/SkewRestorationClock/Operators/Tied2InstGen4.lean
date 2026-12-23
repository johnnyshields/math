/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2CasesGen4
import SkewRestorationClock.Operators.Tied2TwoSelIncl
import SkewRestorationClock.Operators.Tied2InstWrap

/-!
# `ribbonSelIncl_of_cases_gen4` at `twoChart` and at the figure charts

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): every hypothesis of `ribbonSelIncl_of_cases_gen4` (chart facts, `hnosp`,
boards, the head `t`) is produced at `twoChart` (a signature of span `2` in both reads with different
corners: the second signature color enters through `otherPosOr_flip`/`otherPosOr_nonflip`) and at the figure
chart and its half-turn (one read).  No second chart with two colors of span `d` is available below
`N = 17`; `twoChart` is the minimal instance (`p = 6`, `w = 5`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem two_witness_gen4 (hwz : 0 + (twoChart.ω.width + 1) ≤ Prof.span twoProfile + 1) :
    (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : j * 6 + (twoChart.ω.width + 1) ≤ Prof.span twoProfile + 1,
        Incl twoChart.ω.width (j * 6) hwz hws
          (Finset.univ.image (Prof.properCol twoProfile))
          (Finset.univ.image (Prof.properRow twoProfile))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : (1 + 1 - j) * 6 + (twoChart.ω.width + 1) ≤ Prof.span twoProfile + 1,
        Incl twoChart.ω.width ((1 + 1 - j) * 6) hwz hws
          ((Finset.univ.image (Prof.properRow twoProfile)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol twoProfile)).map Fin.revPerm.toEmbedding)) := by
  obtain ⟨hnum1, hw5, -, -, -⟩ := twoChart_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards twoProfile twoProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  exact ribbonSelIncl_of_cases_gen4 (χ := twoChart) (p := 6) (M' := 1) twoChart_isProperLegalOfPitch
    twoChart_chartOf twoChart_isRibbon twoProfile twoProfile (0, 0) twoChart_parent0 rfl rfl
    (by rw [hw5]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      rw [hw5]
      exact ⟨blk_corner_zero_of_cut _ two_cuts9 (by omega) (by omega),
        blk_corner_zero_of_cut _ two_cuts9T (by omega) (by omega)⟩)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)

theorem figure_witness_gen4 (hwz : 0 + (figureChart.ω.width + 1) ≤ Prof.span figureProfile + 1) :
    (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : j * 3 + (figureChart.ω.width + 1) ≤ Prof.span figureProfile + 1,
        Incl figureChart.ω.width (j * 3) hwz hws
          (Finset.univ.image (Prof.properCol figureProfile))
          (Finset.univ.image (Prof.properRow figureProfile))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : (1 + 1 - j) * 3 + (figureChart.ω.width + 1) ≤ Prof.span figureProfile + 1,
        Incl figureChart.ω.width ((1 + 1 - j) * 3) hwz hws
          ((Finset.univ.image (Prof.properRow figureProfile)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol figureProfile)).map Fin.revPerm.toEmbedding)) := by
  obtain ⟨-, hnum1, -, hnum2, -⟩ := figure_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards figureProfile figureProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  exact ribbonSelIncl_of_cases_gen4 (χ := figureChart) (p := 3) (M' := 1)
    figureChart_isProperLegalOfPitch figureChart_isChartOf figureChart_isRibbon figureProfile
    figureProfile (-3, -3) figureChart_parent rfl rfl (by rw [hnum2]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact figure_nosp _ hnum2)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)

end SkewRestorationClock.Operators
