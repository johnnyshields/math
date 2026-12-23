/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2TwoOther
import SkewRestorationClock.Operators.Tied2CasesGen2

/-!
# `RibbonSelIncl` at `twoChart` through the case split

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `lem:include`): the conclusion of `ribbonSelIncl_of_cases_gen2` at
`twoChart`, a chart whose internal head carries a signature of span `2` in both source reads with
different corners (`two_largestOnce`).  The instance produces the chart facts, `hnosp` (both corners of the
head vanish: cuts at `9`), and the input `hU`: the span of the color `s` of the data is `2` (a start of `s`
at local `0` of a read is the signature of that read, unique), and `OtherColorStartsPos` holds for every
color of span `2` (`otherPos_of_flags`).  Supplied: the existence of the boards.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem two_cuts9T : IsCut (antiT (Prof.properPaddedInverse twoProfile)) 9 :=
  (four_cuts_of_heights twoProfile twoProfile rfl rfl (q := 9) (by omega)
    (by rw [twoProfile_span]; omega) (by decide +kernel)
    (by rw [twoProfile_span]; decide +kernel)).1.2

set_option maxRecDepth 100000 in
theorem twoChart_chartOf : twoChart.IsChartOf twoChart.parent := ⟨(0, 0), by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem twoChart_parent0 : twoChart.parent = translate (0, 0) twoProfile.cells := by decide +kernel

theorem two_selIncl (hwz : 0 + (twoChart.ω.width + 1) ≤ Prof.span twoProfile + 1) :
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
  have hF2 := (board_antiT hF (by
      obtain ⟨c1, -⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse twoProfile)
      rw [c1]; exact Prof.properPadded_zero_notMem twoProfile) (by
      obtain ⟨-, c2⟩ := padded_sel_unique hF (Prof.isPaddedInverse_properPaddedInverse twoProfile)
      rw [c2]; exact Prof.properPadded_last_notMem twoProfile)).1
  obtain ⟨hcC, hcI⟩ := padded_sel_unique hH (Prof.isPaddedInverse_properPaddedInverse twoProfile)
  have hflagsH : boardFlags eH = twoFlagsPlain := by
    have hnC : natSet CH = {1, 3, 6, 7, 9, 12, 13, 15} := by
      rw [hcC, natSet_image_properCol, two_natC]
    have hnI : natSet IH = {2, 5, 7, 8, 11, 13, 14, 15} := by
      rw [hcI, natSet_image_properRow, two_natR]
    exact Prod.ext hnI hnC
  refine ribbonSelIncl_of_cases_gen2 (χ := twoChart) (p := 6) (M' := 1) twoChart_isProperLegalOfPitch
    twoChart_chartOf twoChart_isRibbon twoProfile twoProfile (0, 0) twoChart_parent0 rfl rfl
    (by rw [hw5]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      rw [hw5]
      exact ⟨blk_corner_zero_of_cut _ two_cuts9 (by omega) (by omega),
        blk_corner_zero_of_cut _ two_cuts9T (by omega) (by omega)⟩)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega) ?_
  intro s d hs hd0 hdw hCS hmax hsrc0
  -- the span of `s` is `2`
  have h1 := hsrc0 1 le_rfl (by rw [hnum1]; omega)
  have hd2 : d = 2 := by
    unfold startInd at h1
    simp only [add_zero] at h1
    by_cases hP : 1 * 6 ∈ startsColor eF s
    · exact (readSig_unique two_readSig_plain (startsColor_readSig heF hwF hF hs hP hCS).2).symm
    · have hT : 1 * 6 ∈ startsColor (turnPair eF) s := by
        by_contra hT
        rw [if_neg hP, if_neg hT] at h1
        omega
      exact (readSig_unique two_readSig_turned
        (startsColor_readSig (turnPair_mono eF heF) (turnPair_weak eF hwF) hF2 hs hT hCS).2).symm
  subst hd2
  rw [hw5, hnum1]
  refine ⟨fun _ => ?_, fun _ R => ?_⟩
  · exact otherPos_of_flags twoProfile_span heF hwF heH hwH (Or.inl hflagsH) s
  · obtain ⟨hcCr, hcIr⟩ := padded_sel_unique R.hH
      (Prof.isPaddedInverse_properPaddedInverse twoProfile.rotate)
    have hflagsR : boardFlags R.eH = twoFlagsTurn := by
      have hnC : natSet R.CH = {15, 12, 10, 9, 6, 4, 3, 2} := by
        rw [hcCr, natSet_image_properCol, twoRot_natC]
      have hnI : natSet R.IH = {16, 14, 11, 10, 8, 5, 4, 2} := by
        rw [hcIr, natSet_image_properRow, twoRot_natR]
      exact Prod.ext hnI hnC
    exact otherPos_of_flags twoRot_span R.heF R.hwF R.heH R.hwH (Or.inr hflagsR) s

end SkewRestorationClock.Operators
