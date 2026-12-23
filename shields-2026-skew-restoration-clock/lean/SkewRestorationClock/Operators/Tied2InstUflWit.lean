/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstUfl
import SkewRestorationClock.Operators.Tied2Cases

/-!
# The unit branch of `RibbonSelIncl` with the unit in the plain read

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:include`): the conclusion of `ribbonSelIncl_unit_flip` at `uflChart`, proved from
hypotheses the instance produces.

Produced: the chart facts, `hnosp` (`ufl_nosp`), the absence of a positive signature (`ufl_nopos`), the
unit count `1` at `t = 1` (one unit start, in the plain read: selections `{2, 4}`, turned `{1, 3}`), and the
unit start at `w = 1` on the boards of the half-turn (selections `{1, 3}`).  Supplied: only the existence of
the boards (`span_head_boards`, `rotBoards_nonempty`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Ribbon.Homog SkewRestorationClock.Words

theorem uflRot_span : Prof.span uflProfile.rotate = 5 := by decide +kernel

theorem uflRot_natC : natC uflProfile.rotate = {1, 3} := by decide +kernel

theorem uflRot_natR : natR uflProfile.rotate = {1, 3} := by decide +kernel

theorem ufl_witness (hwz : 0 + (uflChart.ω.width + 1) ≤ Prof.span uflProfile + 1) :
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
  obtain ⟨R⟩ := rotBoards_nonempty uflProfile uflProfile rfl rfl
  obtain ⟨hcC, hcI⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse uflProfile)
  have hnC : natSet CF = {2, 4} := by rw [hcC, natSet_image_properCol, ufl_natC]
  have hnI : natSet IF = {2, 4} := by rw [hcI, natSet_image_properRow, ufl_natR]
  have hfl : boardFlags eF = (({2, 4} : Finset ℕ), ({2, 4} : Finset ℕ)) := Prod.ext hnI hnC
  have hunit : ∀ x, x ∈ startsColor eF 1 ↔
      (x < Prof.span uflProfile + 1 ∧ x ∈ ({2, 4} : Finset ℕ) ∧ x ∈ ({2, 4} : Finset ℕ) ∧
        hAt (({2, 4} : Finset ℕ), ({2, 4} : Finset ℕ)) x = 0) := by
    intro x
    rw [mem_startsUnit_flags heF hwF, hfl]
  have hrev : revFlags (Prof.span uflProfile) (({2, 4} : Finset ℕ), ({2, 4} : Finset ℕ)) =
      (({1, 3} : Finset ℕ), ({1, 3} : Finset ℕ)) := by
    rw [uflProfile_span]; decide +kernel
  have hunitT : ∀ x, x ∈ startsColor (turnPair eF) 1 ↔
      (x < Prof.span uflProfile + 1 ∧ x ∈ ({1, 3} : Finset ℕ) ∧ x ∈ ({1, 3} : Finset ℕ) ∧
        hAt (({1, 3} : Finset ℕ), ({1, 3} : Finset ℕ)) x = 0) := by
    intro x
    rw [mem_startsUnit_flags (turnPair_mono eF heF) (turnPair_weak eF hwF), boardFlags_turn, hfl,
      hrev]
  have h2 : 2 ∈ startsColor eF 1 := by
    rw [hunit]
    exact ⟨by rw [uflProfile_span]; omega, by decide, by decide, by decide +kernel⟩
  have h2T : 2 ∉ startsColor (turnPair eF) 1 := by
    intro h
    rw [hunitT] at h
    obtain ⟨-, h1, -⟩ := h
    revert h1; decide
  have hone : startInd (startsColor eF 1) 2 1 0 + startInd (startsColor (turnPair eF) 1) 2 1 0 = 1 := by
    simp [startInd, h2, h2T]
  have hplain : 1 * 2 ∈ startsColor eF 1 := by simpa using h2
  -- the boards of the half-turn
  obtain ⟨hcCr, hcIr⟩ := padded_sel_unique R.hH
    (Prof.isPaddedInverse_properPaddedInverse uflProfile.rotate)
  have hnCr : natSet R.CH = {1, 3} := by rw [hcCr, natSet_image_properCol, uflRot_natC]
  have hnIr : natSet R.IH = {1, 3} := by rw [hcIr, natSet_image_properRow, uflRot_natR]
  have hflr : boardFlags R.eH = (({1, 3} : Finset ℕ), ({1, 3} : Finset ℕ)) := Prod.ext hnIr hnCr
  have hown : uflChart.ω.width ∈ startsColor R.eH 1 := by
    rw [hw1, mem_startsUnit_flags R.heH R.hwH, hflr]
    exact ⟨by rw [uflRot_span]; omega, by decide, by decide, by decide +kernel⟩
  exact ribbonSelIncl_unit_flip (χ := uflChart) (p := 2) (M' := 1) uflChart_isProperLegalOfPitch
    uflChart_isChartOf uflChart_isRibbon uflProfile uflProfile (-1, 1) uflChart_parent rfl rfl
    (by rw [hw1]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact ufl_nosp _ hw1)
    hF eF heF hwF (t := 1) le_rfl (by rw [hnum1]; omega) (ufl_nopos _ hw1) hone hplain
    R.hF R.hH R.eF R.eH R.heF R.hwF R.heH R.hwH hown

end SkewRestorationClock.Operators
