/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstGen4
import SkewRestorationClock.Operators.Tied2InstWrap

/-!
# `ribbonSelIncl_of_cases_gen4` at the unit, unit-flip, zero-row and half-turned figure charts

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:include`, `lem:unique-end`): every hypothesis of `ribbonSelIncl_of_cases_gen4` is
instantiated at the unit chart, the unit-flip chart and the zero-row chart (width `1`, mate equal to the
source) and at the half-turn of the figure chart (mate equal to the half-turn of its source).  With
`two_witness_gen4`, `twoB_witness_gen4` and `figure_witness_gen4` these are the charts at which the
final nonspanning route has an instance.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Ribbon.Homog SkewRestorationClock.Words

theorem unit_witness_gen4 (hwz : 0 + (unitChart.ω.width + 1) ≤ Prof.span unitProfile + 1) :
    (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : j * 2 + (unitChart.ω.width + 1) ≤ Prof.span unitProfile + 1,
        Incl unitChart.ω.width (j * 2) hwz hws
          (Finset.univ.image (Prof.properCol unitProfile))
          (Finset.univ.image (Prof.properRow unitProfile))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : (1 + 1 - j) * 2 + (unitChart.ω.width + 1) ≤ Prof.span unitProfile + 1,
        Incl unitChart.ω.width ((1 + 1 - j) * 2) hwz hws
          ((Finset.univ.image (Prof.properRow unitProfile)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol unitProfile)).map Fin.revPerm.toEmbedding)) := by
  obtain ⟨hnum1, hw1, -, -⟩ := unitChart_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards unitProfile unitProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  exact ribbonSelIncl_of_cases_gen4 (χ := unitChart) (p := 2) (M' := 1) unitChart_isProperLegalOfPitch
    unitChart_isChartOf unitChart_isRibbon unitProfile unitProfile (-1, 1) unitChart_parent rfl rfl
    (by rw [hw1]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact unit_nosp _ hw1)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)

theorem ufl_witness_gen4 (hwz : 0 + (uflChart.ω.width + 1) ≤ Prof.span uflProfile + 1) :
    (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : j * 2 + (uflChart.ω.width + 1) ≤ Prof.span uflProfile + 1,
        Incl uflChart.ω.width (j * 2) hwz hws
          (Finset.univ.image (Prof.properCol uflProfile))
          (Finset.univ.image (Prof.properRow uflProfile))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : (1 + 1 - j) * 2 + (uflChart.ω.width + 1) ≤ Prof.span uflProfile + 1,
        Incl uflChart.ω.width ((1 + 1 - j) * 2) hwz hws
          ((Finset.univ.image (Prof.properRow uflProfile)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol uflProfile)).map Fin.revPerm.toEmbedding)) := by
  obtain ⟨hnum1, hw1, -, -⟩ := uflChart_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards uflProfile uflProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  exact ribbonSelIncl_of_cases_gen4 (χ := uflChart) (p := 2) (M' := 1) uflChart_isProperLegalOfPitch
    uflChart_isChartOf uflChart_isRibbon uflProfile uflProfile (-1, 1) uflChart_parent rfl rfl
    (by rw [hw1]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact ufl_nosp _ hw1)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)

theorem zero_witness_gen4 (hwz : 0 + (zeroChart.ω.width + 1) ≤ Prof.span zeroProfile + 1) :
    (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : j * 2 + (zeroChart.ω.width + 1) ≤ Prof.span zeroProfile + 1,
        Incl zeroChart.ω.width (j * 2) hwz hws
          (Finset.univ.image (Prof.properCol zeroProfile))
          (Finset.univ.image (Prof.properRow zeroProfile))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : (1 + 1 - j) * 2 + (zeroChart.ω.width + 1) ≤ Prof.span zeroProfile + 1,
        Incl zeroChart.ω.width ((1 + 1 - j) * 2) hwz hws
          ((Finset.univ.image (Prof.properRow zeroProfile)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol zeroProfile)).map Fin.revPerm.toEmbedding)) := by
  obtain ⟨hnum1, hw1, -, -⟩ := zeroChart_numbers
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ := span_head_boards zeroProfile zeroProfile rfl rfl
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  exact ribbonSelIncl_of_cases_gen4 (χ := zeroChart) (p := 2) (M' := 1) zeroChart_isProperLegalOfPitch
    zeroChart_isChartOf zeroChart_isRibbon zeroProfile zeroProfile (-2, 0) zeroChart_parent rfl rfl
    (by rw [hw1]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact zero_nosp _ hw1)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)

theorem figureRot_witness_gen4
    (hwz : 0 + (figureChart.rotate.ω.width + 1) ≤ Prof.span figureProfile.rotate + 1) :
    (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : j * 3 + (figureChart.rotate.ω.width + 1) ≤ Prof.span figureProfile.rotate + 1,
        Incl figureChart.rotate.ω.width (j * 3) hwz hws
          (Finset.univ.image (Prof.properCol figureProfile.rotate))
          (Finset.univ.image (Prof.properRow figureProfile.rotate))) ∧
      (∀ j, 1 ≤ j → j < 1 + 1 →
        ∀ hws : (1 + 1 - j) * 3 + (figureChart.rotate.ω.width + 1) ≤
          Prof.span figureProfile.rotate + 1,
        Incl figureChart.rotate.ω.width ((1 + 1 - j) * 3) hwz hws
          ((Finset.univ.image (Prof.properRow figureProfile.rotate)).map Fin.revPerm.toEmbedding)
          ((Finset.univ.image (Prof.properCol figureProfile.rotate)).map Fin.revPerm.toEmbedding)) := by
  obtain ⟨-, hnum1, -, hnum2, -⟩ := figure_numbers
  obtain ⟨hχ', hF'', hD', ⟨v', hFeq'⟩, hS', hwid, hspan⟩ := rot_chart_data
    figureChart_isProperLegalOfPitch figureChart_isChartOf figureChart_isRibbon figureProfile
    figureProfile (-3, -3) figureChart_parent rfl
  have hw2 : figureChart.rotate.ω.width = 2 := by rw [hwid, hnum2]
  have hM2 : span figureChart.rotate.D = 2 := by rw [hspan, hnum1]
  have hm' : Prof.span figureProfile.rotate = Prof.span figureProfile.rotate := rfl
  obtain ⟨CF, IF, CH, IH, hF, hH, -⟩ :=
    span_head_boards figureProfile.rotate figureProfile.rotate hS' hm'
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF)
  have hwF := padded_col_le_row hF eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH)
  have hwH := padded_col_le_row hH eH heH
  exact ribbonSelIncl_of_cases_gen4 (χ := figureChart.rotate) (p := 3) (M' := 1) hχ' hF'' hD'
    figureProfile.rotate figureProfile.rotate v' hFeq' hS' hm' (by rw [hw2]; omega)
    (by rw [hM2]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hM2] at h2; omega
      subst this
      rw [hw2]
      have h := figure_nosp 2 rfl
      rw [blk_rot, blk_rot_anti]
      exact ⟨h.2, h.1⟩)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hM2]; omega)

end SkewRestorationClock.Operators
