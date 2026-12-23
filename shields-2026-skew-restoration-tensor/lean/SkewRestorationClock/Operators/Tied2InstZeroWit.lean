/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2InstZeroWit.lean (non-vacuity witness of the nonspanning branch (zeroChart))
import SkewRestorationClock.Operators.Tied2InstZero
import SkewRestorationClock.Operators.Tied2Cases1

/-!
# The zero-row branch of `RibbonSelIncl` at `zeroChart`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:include`): the conclusion of `ribbonSelIncl_noPosSig_even_branch` at `zeroChart`,
proved from hypotheses the instance produces.

Produced: the chart facts, `hnosp` (`zero_nosp`), the absence of a positive signature (`zero_nopos`) and
the even unit count (`2`, a unit start at `t p = 2` in each reading).  Supplied: only the existence of
the boards (`span_head_boards`, `exists_sorted_pairing`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Ribbon.Homog SkewRestorationClock.Words

theorem zero_witness (hwz : 0 + (zeroChart.ω.width + 1) ≤ Prof.span zeroProfile + 1) :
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
  obtain ⟨e1, e2⟩ := padded_sel_unique hF hH
  subst e1 e2
  obtain ⟨hcC, hcI⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse zeroProfile)
  have hnC : natSet CF = {1, 2, 3, 4} := by rw [hcC, natSet_image_properCol, zero_natC]
  have hnI : natSet IF = {1, 2, 3, 4} := by rw [hcI, natSet_image_properRow, zero_natR]
  have hfl : boardFlags eF = (({1, 2, 3, 4} : Finset ℕ), ({1, 2, 3, 4} : Finset ℕ)) := Prod.ext hnI hnC
  have hunit : ∀ x, x ∈ startsColor eF 1 ↔
      (x < Prof.span zeroProfile + 1 ∧ x ∈ ({1, 2, 3, 4} : Finset ℕ) ∧
        x ∈ ({1, 2, 3, 4} : Finset ℕ) ∧
        hAt (({1, 2, 3, 4} : Finset ℕ), ({1, 2, 3, 4} : Finset ℕ)) x = 0) := by
    intro x
    rw [mem_startsUnit_flags heF hwF, hfl]
  have hrev : revFlags (Prof.span zeroProfile)
      (({1, 2, 3, 4} : Finset ℕ), ({1, 2, 3, 4} : Finset ℕ)) =
      (({1, 2, 3, 4} : Finset ℕ), ({1, 2, 3, 4} : Finset ℕ)) := by
    rw [zeroProfile_span]; decide +kernel
  have hunitT : ∀ x, x ∈ startsColor (turnPair eF) 1 ↔
      (x < Prof.span zeroProfile + 1 ∧ x ∈ ({1, 2, 3, 4} : Finset ℕ) ∧
        x ∈ ({1, 2, 3, 4} : Finset ℕ) ∧
        hAt (({1, 2, 3, 4} : Finset ℕ), ({1, 2, 3, 4} : Finset ℕ)) x = 0) := by
    intro x
    rw [mem_startsUnit_flags (turnPair_mono eF heF) (turnPair_weak eF hwF), boardFlags_turn, hfl,
      hrev]
  have h2 : 2 ∈ startsColor eF 1 := by
    rw [hunit]
    exact ⟨by rw [zeroProfile_span]; omega, by decide, by decide, by decide +kernel⟩
  have h2T : 2 ∈ startsColor (turnPair eF) 1 := by
    rw [hunitT]
    exact ⟨by rw [zeroProfile_span]; omega, by decide, by decide, by decide +kernel⟩
  have heven : ¬ (startInd (startsColor eF 1) 2 1 0 + startInd (startsColor (turnPair eF) 1) 2 1 0 = 1) := by
    simp [startInd, h2, h2T]
  exact ribbonSelIncl_noPosSig_even_branch (χ := zeroChart) (p := 2) (M' := 1)
    zeroChart_isProperLegalOfPitch zeroChart_isChartOf zeroChart_isRibbon zeroProfile zeroProfile
    (-2, 0) zeroChart_parent rfl rfl (by rw [hw1]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      exact zero_nosp _ hw1)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega) (zero_nopos _ hw1) heven

end SkewRestorationClock.Operators
