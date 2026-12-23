/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstUnitWit
import SkewRestorationClock.Operators.Tied2InstUflWit
import SkewRestorationClock.Operators.Tied2InstZeroWit
import SkewRestorationClock.Operators.Tied2CasesFree2

/-!
# The unit and zero-row instances through the single case-split theorem

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:include`): `unit_witness_free2`, `ufl_witness_free2`, `zero_witness_free2` are the
conclusions of `ribbonSelIncl_of_cases_free2` at `unitChart`, `uflChart`, `zeroChart`.  The wrapper chooses
the branch (unit in the turned read, unit in the plain read, zero row) by itself; the instance produces the
chart facts, `hnosp`, and `hone` (no positive signature in either read, so no span has a signature in both).
Only the existence of the boards is supplied.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Ribbon.Homog SkewRestorationClock.Words

theorem unit_witness_free2 (hwz : 0 + (unitChart.ω.width + 1) ≤ Prof.span unitProfile + 1) :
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
  exact ribbonSelIncl_of_cases_free2 (χ := unitChart) (p := 2) (M' := 1) unitChart_isProperLegalOfPitch
    unitChart_isChartOf unitChart_isRibbon unitProfile unitProfile (-1, 1) unitChart_parent rfl rfl
    (by rw [hw1]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact unit_nosp _ hw1)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)
    (fun d hd0 hdw _ h => (unit_nopos _ hw1).1 ⟨d, hd0, hdw, h.1⟩)

theorem ufl_witness_free2 (hwz : 0 + (uflChart.ω.width + 1) ≤ Prof.span uflProfile + 1) :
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
  exact ribbonSelIncl_of_cases_free2 (χ := uflChart) (p := 2) (M' := 1) uflChart_isProperLegalOfPitch
    uflChart_isChartOf uflChart_isRibbon uflProfile uflProfile (-1, 1) uflChart_parent rfl rfl
    (by rw [hw1]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact ufl_nosp _ hw1)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)
    (fun d hd0 hdw _ h => (ufl_nopos _ hw1).1 ⟨d, hd0, hdw, h.1⟩)

theorem zero_witness_free2 (hwz : 0 + (zeroChart.ω.width + 1) ≤ Prof.span zeroProfile + 1) :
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
  exact ribbonSelIncl_of_cases_free2 (χ := zeroChart) (p := 2) (M' := 1) zeroChart_isProperLegalOfPitch
    zeroChart_isChartOf zeroChart_isRibbon zeroProfile zeroProfile (-2, 0) zeroChart_parent rfl rfl
    (by rw [hw1]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact zero_nosp _ hw1)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)
    (fun d hd0 hdw _ h => (zero_nopos _ hw1).1 ⟨d, hd0, hdw, h.1⟩)

end SkewRestorationClock.Operators
