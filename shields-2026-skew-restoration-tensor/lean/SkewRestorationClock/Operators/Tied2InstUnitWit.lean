/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2InstUnitWit.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2InstUnit

/-!
# The unit branch of `RibbonSelIncl` at `unitChart`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:include`): the conclusion of `ribbonSelIncl_unit_branch` at `unitChart`, proved from
hypotheses the instance produces.

Produced: the chart facts (`unitChart_isProperLegalOfPitch`, `unitChart_isChartOf`, `unitChart_isRibbon`,
`unitChart_parent`), `hnosp` (`unit_nosp`), the absence of a positive signature (`unit_nopos`), the unit
count `1` at `t = 1` (one unit start, in the turned read), the orientation (no unit start in the plain
read), and the mate's unit start at `w = 1` (the mate is the source).  Supplied: only the existence of
the boards (`span_head_boards`, `exists_sorted_pairing`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Ribbon.Homog SkewRestorationClock.Words

theorem unit_witness (hwz : 0 + (unitChart.ω.width + 1) ≤ Prof.span unitProfile + 1) :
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
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hH
  subst e1 e2
  obtain ⟨hcC, hcI⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse unitProfile)
  have hnC : natSet CF = {1, 3} := by rw [hcC, natSet_image_properCol, unit_natC]
  have hnI : natSet IF = {1, 3} := by rw [hcI, natSet_image_properRow, unit_natR]
  have hfl : boardFlags eF = (({1, 3} : Finset ℕ), ({1, 3} : Finset ℕ)) := Prod.ext hnI hnC
  have hunit : ∀ x, x ∈ startsColor eF 1 ↔
      (x < Prof.span unitProfile + 1 ∧ x ∈ ({1, 3} : Finset ℕ) ∧ x ∈ ({1, 3} : Finset ℕ) ∧
        hAt (({1, 3} : Finset ℕ), ({1, 3} : Finset ℕ)) x = 0) := by
    intro x
    rw [mem_startsUnit_flags heF hwF, hfl]
  have hunitH : ∀ x, x ∈ startsColor eH 1 ↔
      (x < Prof.span unitProfile + 1 ∧ x ∈ ({1, 3} : Finset ℕ) ∧ x ∈ ({1, 3} : Finset ℕ) ∧
        hAt (({1, 3} : Finset ℕ), ({1, 3} : Finset ℕ)) x = 0) := by
    intro x
    rw [mem_startsUnit_flags heH hwH]
    have : boardFlags eH = (({1, 3} : Finset ℕ), ({1, 3} : Finset ℕ)) := hfl
    rw [this]
  have hrev : revFlags (Prof.span unitProfile) (({1, 3} : Finset ℕ), ({1, 3} : Finset ℕ)) =
      (({2, 4} : Finset ℕ), ({2, 4} : Finset ℕ)) := by
    rw [unitProfile_span]; decide +kernel
  have hunitT : ∀ x, x ∈ startsColor (turnPair eF) 1 ↔
      (x < Prof.span unitProfile + 1 ∧ x ∈ ({2, 4} : Finset ℕ) ∧ x ∈ ({2, 4} : Finset ℕ) ∧
        hAt (({2, 4} : Finset ℕ), ({2, 4} : Finset ℕ)) x = 0) := by
    intro x
    rw [mem_startsUnit_flags (turnPair_mono eF heF) (turnPair_weak eF hwF), boardFlags_turn, hfl,
      hrev]
  have h2 : 2 ∉ startsColor eF 1 := by
    intro h
    rw [hunit] at h
    obtain ⟨-, h1, -⟩ := h
    revert h1; decide
  have h2T : 2 ∈ startsColor (turnPair eF) 1 := by
    rw [hunitT]
    exact ⟨by rw [unitProfile_span]; omega, by decide, by decide, by decide +kernel⟩
  have hone : startInd (startsColor eF 1) 2 1 0 + startInd (startsColor (turnPair eF) 1) 2 1 0 = 1 := by
    simp [startInd, h2, h2T]
  have hor : 1 * 2 ∉ startsColor eF 1 := by simpa using h2
  have hown : unitChart.ω.width ∈ startsColor eH 1 := by
    rw [hw1, hunitH]
    exact ⟨by rw [unitProfile_span]; omega, by decide, by decide, by decide +kernel⟩
  exact ribbonSelIncl_unit_branch (χ := unitChart) (p := 2) (M' := 1) unitChart_isProperLegalOfPitch
    unitChart_isChartOf unitChart_isRibbon unitProfile unitProfile (-1, 1) unitChart_parent rfl rfl
    (by rw [hw1]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact unit_nosp _ hw1)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega) (unit_nopos _ hw1) hone hor hown

end SkewRestorationClock.Operators
