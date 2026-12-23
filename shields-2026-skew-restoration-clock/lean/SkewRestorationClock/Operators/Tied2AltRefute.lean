/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2Alternatives

/-!
# `RibbonNonspanningInputs` is false

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`prop:ribbon-outer`, `sec:heads`).  At the unit chart (`unitChart`, source `unitProfile`) take the mate to
be the half-turn `unitProfile.rotate` of the source: it has the same Schur function and no spanning
internal head, but the terminal unit of its plain reading is not at `w` (the selections of its board are
`{2, 4}`, those of the source `{1, 3}`), so `UnitInputs` fails.  Hence `Domino.RibbonNonspanningInputs`
(a statement about every chart and every mate) is refuted: `not_ribbonNonspanningInputs`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon SkewRestorationClock.Ribbon.Homog
  SkewRestorationClock.Domino PowerSeries Matrix

theorem unitRot_natC : natC unitProfile.rotate = {2, 4} := by decide +kernel

theorem unitRot_natR : natR unitProfile.rotate = {2, 4} := by decide +kernel

theorem not_ribbonNonspanningInputs : ¬ RibbonNonspanningInputs := by
  intro hin
  obtain ⟨hnum1, hw1, -, -⟩ := unitChart_numbers
  have hS : unitProfile.schur = unitProfile.rotate.schur := (Profile.schur_rotate unitProfile).symm
  have hm : Prof.span unitProfile.rotate = Prof.span unitProfile :=
    SkewRestorationClock.Domino.span_rotate_eq unitProfile
  have hns : NoSpanMate unitProfile unitProfile.rotate hm 2 unitChart.ω.width (span unitChart.D) := by
    intro t h1 h2
    have : t = 1 := by rw [hnum1] at h2; omega
    subst this
    have e : (hm ▸ Prof.properPaddedInverse unitProfile.rotate) =
        antiT (Prof.properPaddedInverse unitProfile) := properPaddedInverse_rotate unitProfile
    rw [e, antiT_antiT]
    have h := unit_nosp _ hw1
    exact ⟨h.2, h.1⟩
  obtain ⟨CF, IF, CH, IH, hF0, hH0, -⟩ := span_head_boards unitProfile unitProfile.rotate hS hm
  obtain ⟨eF, heF⟩ := exists_sorted_pairing (padded_card_eq hF0)
  have hwF := padded_col_le_row hF0 eF heF
  obtain ⟨eH, heH⟩ := exists_sorted_pairing (padded_card_eq hH0)
  have hwH := padded_col_le_row hH0 eH heH
  obtain ⟨-, hUnit⟩ := hin unitChart.parent unitChart 2 unitChart_isProperLegalOfPitch
    unitChart_isChartOf unitChart_isRibbon unitProfile (-1, 1) unitChart_parent unitProfile.rotate hS
    (by rw [hw1]; omega) hm hns hF0 hH0 eF eH
  -- the source has no unit start at `2`
  obtain ⟨hcC, hcI⟩ := padded_sel_unique hF0 (Prof.isPaddedInverse_properPaddedInverse unitProfile)
  have hnC : natSet CF = {1, 3} := by rw [hcC, natSet_image_properCol, unit_natC]
  have hnI : natSet IF = {1, 3} := by rw [hcI, natSet_image_properRow, unit_natR]
  have hfl : boardFlags eF = (({1, 3} : Finset ℕ), ({1, 3} : Finset ℕ)) := Prod.ext hnI hnC
  have h2 : 1 * 2 ∉ startsColor eF 1 := by
    intro h
    rw [one_mul, mem_startsUnit_flags heF hwF, hfl] at h
    obtain ⟨-, h1, -⟩ := h
    revert h1; decide
  -- but the mate's board has no unit start at `w = 1`
  obtain ⟨hc, hi⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse unitProfile.rotate) hH0
  have hnCH : natSet CH = {2, 4} := by rw [hc, natSet_image_properCol, unitRot_natC]
  have hnIH : natSet IH = {2, 4} := by rw [hi, natSet_image_properRow, unitRot_natR]
  have hflH : boardFlags eH = (({2, 4} : Finset ℕ), ({2, 4} : Finset ℕ)) := Prod.ext hnIH hnCH
  have hown := hUnit.1 h2
  unfold UnitInputs at hown
  rw [hw1, mem_startsUnit_flags heH hwH, hflH] at hown
  obtain ⟨-, h1, -⟩ := hown
  revert h1; decide

end SkewRestorationClock.Operators
