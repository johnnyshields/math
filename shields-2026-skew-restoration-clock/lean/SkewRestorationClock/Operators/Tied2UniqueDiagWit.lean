/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2UniqueDiag
import SkewRestorationClock.Operators.Tied2UniqueWit

/-!
# `lem:unique-end`, the `d`-diagonal of the row-deleted `X`: instances

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): every hypothesis of `unique_end_diag_chart` holds at `twoChart`,
`twoBChart` (a span-`2` signature in both reads with different corners) and the figure chart, at the head
`t = 1` with the mate equal to the source.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem two_witness_diag (hwz : 0 + (twoChart.ω.width + 1) ≤ Prof.span twoProfile + 1) :
    ∃ d : ℕ, 0 < d ∧ d ≤ twoChart.ω.width ∧
      (ReadSig (Prof.properPaddedInverse twoProfile) (1 * 6) d ∨
        ReadSig (antiT (Prof.properPaddedInverse twoProfile)) (1 * 6) d) ∧
      ∀ X : Matrix (Fin (twoChart.ω.width + 1)) (Fin (twoChart.ω.width + 1)) LambdaField,
        (∀ c, X 0 c = 0) →
        (∀ a c, a ≠ 0 →
          X a c = (blk (projOp (Prof.span twoProfile) (Prof.properPaddedInverse twoProfile) jtSeries) (1 * 6)
              (1 * 6) (twoChart.ω.width + 1) -
            blk (projOp (Prof.span twoProfile) (Prof.properPaddedInverse twoProfile) jtSeries) 0 0
              (twoChart.ω.width + 1)) a c) →
        ∀ l, dDiag X d l = 0 := by
  obtain ⟨hnum1, hw5, -, -, -⟩ := twoChart_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards twoProfile twoProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  exact unique_end_diag_chart (χ := twoChart) (p := 6) (M' := 1) twoChart_isProperLegalOfPitch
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

theorem figure_witness_diag (hwz : 0 + (figureChart.ω.width + 1) ≤ Prof.span figureProfile + 1) :
    ∃ d : ℕ, 0 < d ∧ d ≤ figureChart.ω.width ∧
      (ReadSig (Prof.properPaddedInverse figureProfile) (1 * 3) d ∨
        ReadSig (antiT (Prof.properPaddedInverse figureProfile)) (1 * 3) d) ∧
      ∀ X : Matrix (Fin (figureChart.ω.width + 1)) (Fin (figureChart.ω.width + 1)) LambdaField,
        (∀ c, X 0 c = 0) →
        (∀ a c, a ≠ 0 →
          X a c = (blk (projOp (Prof.span figureProfile) (Prof.properPaddedInverse figureProfile) jtSeries) (1 * 3)
              (1 * 3) (figureChart.ω.width + 1) -
            blk (projOp (Prof.span figureProfile) (Prof.properPaddedInverse figureProfile) jtSeries) 0 0
              (figureChart.ω.width + 1)) a c) →
        ∀ l, dDiag X d l = 0 := by
  obtain ⟨-, hnum1, -, hnum2, -⟩ := figure_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards figureProfile figureProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  exact unique_end_diag_chart (χ := figureChart) (p := 3) (M' := 1)
    figureChart_isProperLegalOfPitch figureChart_isChartOf figureChart_isRibbon figureProfile
    figureProfile (-3, -3) figureChart_parent rfl rfl (by rw [hnum2]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact figure_nosp _ hnum2)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)
    figure_largestOnce

theorem twoB_witness_diag (hwz : 0 + (twoBChart.ω.width + 1) ≤ Prof.span twoBProfile + 1) :
    ∃ d : ℕ, 0 < d ∧ d ≤ twoBChart.ω.width ∧
      (ReadSig (Prof.properPaddedInverse twoBProfile) (1 * 6) d ∨
        ReadSig (antiT (Prof.properPaddedInverse twoBProfile)) (1 * 6) d) ∧
      ∀ X : Matrix (Fin (twoBChart.ω.width + 1)) (Fin (twoBChart.ω.width + 1)) LambdaField,
        (∀ c, X 0 c = 0) →
        (∀ a c, a ≠ 0 →
          X a c = (blk (projOp (Prof.span twoBProfile) (Prof.properPaddedInverse twoBProfile) jtSeries) (1 * 6)
              (1 * 6) (twoBChart.ω.width + 1) -
            blk (projOp (Prof.span twoBProfile) (Prof.properPaddedInverse twoBProfile) jtSeries) 0 0
              (twoBChart.ω.width + 1)) a c) →
        ∀ l, dDiag X d l = 0 := by
  obtain ⟨hnum1, hw5, -, -, -⟩ := twoBChart_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards twoBProfile twoBProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  exact unique_end_diag_chart (χ := twoBChart) (p := 6) (M' := 1) twoBChart_isProperLegalOfPitch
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
