/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2UniqueBranch
import SkewRestorationClock.Operators.Tied2InstGen4
import SkewRestorationClock.Operators.Tied2TwoBInst

/-!
# `lem:unique-end` for a ribbon chart: all hypotheses hold at three instances

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): every hypothesis of `ribbonSelIncl_unique_end_branch` (the chart, the
mate equal to the source, `hnosp`, the boards with their sorted pairings, and a largest signature
occurring once in the pair of source reads) holds at `twoChart` and `twoBChart` (a span-`2` signature in
both reads with different corners, the reads exchanged) and at the figure chart (a signature in one read),
so the statement is about nonempty families.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem two_witness_unique (hwz : 0 + (twoChart.ω.width + 1) ≤ Prof.span twoProfile + 1) :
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
  exact ribbonSelIncl_unique_end_branch (χ := twoChart) (p := 6) (M' := 1) twoChart_isProperLegalOfPitch
    twoChart_chartOf twoChart_isRibbon twoProfile twoProfile (0, 0) twoChart_parent0 rfl rfl
    (by rw [hw5]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      rw [hw5]
      exact ⟨blk_corner_zero_of_cut _ two_cuts9 (by omega) (by omega),
        blk_corner_zero_of_cut _ two_cuts9T (by omega) (by omega)⟩)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)
    (by rw [hw5]; exact two_largestOnce)

theorem figure_witness_unique (hwz : 0 + (figureChart.ω.width + 1) ≤ Prof.span figureProfile + 1) :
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
  exact ribbonSelIncl_unique_end_branch (χ := figureChart) (p := 3) (M' := 1)
    figureChart_isProperLegalOfPitch figureChart_isChartOf figureChart_isRibbon figureProfile
    figureProfile (-3, -3) figureChart_parent rfl rfl (by rw [hnum2]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact figure_nosp _ hnum2)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)
    figure_largestOnce

theorem twoB_witness_unique (hwz : 0 + (twoBChart.ω.width + 1) ≤ Prof.span twoBProfile + 1) :
    (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : j * 6 + (twoBChart.ω.width + 1) ≤ Prof.span twoBProfile + 1,
        Incl twoBChart.ω.width (j * 6) hwz hws
          (Finset.univ.image (Prof.properCol twoBProfile))
          (Finset.univ.image (Prof.properRow twoBProfile))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : (1 + 1 - j) * 6 + (twoBChart.ω.width + 1) ≤ Prof.span twoBProfile + 1,
        Incl twoBChart.ω.width ((1 + 1 - j) * 6) hwz hws
          ((Finset.univ.image (Prof.properRow twoBProfile)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol twoBProfile)).map Fin.revPerm.toEmbedding)) := by
  obtain ⟨hnum1, hw5, -, -, -⟩ := twoBChart_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards twoBProfile twoBProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  exact ribbonSelIncl_unique_end_branch (χ := twoBChart) (p := 6) (M' := 1) twoBChart_isProperLegalOfPitch
    twoBChart_chartOf twoBChart_isRibbon twoBProfile twoBProfile (0, 0) twoBChart_parent rfl rfl
    (by rw [hw5]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      rw [hw5]
      exact ⟨blk_corner_zero_of_cut _ twoB_cuts9 (by omega) (by omega),
        blk_corner_zero_of_cut _ twoB_cuts9T (by omega) (by omega)⟩)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)
    (by rw [hw5]; exact twoB_largestOnce)

end SkewRestorationClock.Operators
