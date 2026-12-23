/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2InstTwoB
import SkewRestorationClock.Operators.Tied2InstGen4

/-!
# `twoBChart`: a signature of span `2` in both reads, with different corners

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `lem:include`): at the head `t = 1` of `twoBProfile` the plain board has
the initial signature `[0, 2]` with local column `{0}`, row `{2}` and the turned board has `[0, 2]` with
local columns `{0, 1}`, rows `{1, 2}`; both are `ReadSig` of span `2` and the corners differ
(`twoB_corner_ne`), so `LargestOnce` holds without the one-read condition (`twoB_largestOnce`).  The
reads are exchanged compared with `twoChart`.  `twoB_witness_gen4` instantiates every hypothesis of
`ribbonSelIncl_of_cases_gen4` at `twoBChart`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem twoBRot_span : Prof.span twoBProfile.rotate = 17 := by decide +kernel

theorem twoBRot_natC : natC twoBProfile.rotate = {15, 13, 12, 9, 7, 6, 3, 2, 1} := by decide +kernel

theorem twoBRot_natR : natR twoBProfile.rotate = {16, 14, 13, 11, 8, 7, 5, 2, 1} := by decide +kernel

theorem twoB_hw : 6 + (2 + 1) ≤ Prof.span twoBProfile + 1 := by rw [twoBProfile_span]; omega
theorem twoBRot_hw : 6 + (2 + 1) ≤ Prof.span twoBProfile.rotate + 1 := by rw [twoBRot_span]; omega

theorem twoB_cuts6 : IsCut (Prof.properPaddedInverse twoBProfile) 6 :=
  (four_cuts_of_heights twoBProfile twoBProfile rfl rfl (q := 6) (by omega)
    (by rw [twoBProfile_span]; omega) (by decide +kernel)
    (by rw [twoBProfile_span]; decide +kernel)).1.1

theorem twoB_cuts9 : IsCut (Prof.properPaddedInverse twoBProfile) 9 :=
  (four_cuts_of_heights twoBProfile twoBProfile rfl rfl (q := 9) (by omega)
    (by rw [twoBProfile_span]; omega) (by decide +kernel)
    (by rw [twoBProfile_span]; decide +kernel)).1.1

theorem twoB_cuts9T : IsCut (antiT (Prof.properPaddedInverse twoBProfile)) 9 :=
  (four_cuts_of_heights twoBProfile twoBProfile rfl rfl (q := 9) (by omega)
    (by rw [twoBProfile_span]; omega) (by decide +kernel)
    (by rw [twoBProfile_span]; decide +kernel)).1.2

theorem twoBRot_cuts6 : IsCut (Prof.properPaddedInverse twoBProfile.rotate) 6 :=
  (four_cuts_of_heights twoBProfile.rotate twoBProfile.rotate rfl rfl (q := 6) (by omega)
    (by rw [twoBRot_span]; omega) (by decide +kernel)
    (by rw [twoBRot_span]; decide +kernel)).1.1

theorem twoBRot_cuts9 : IsCut (Prof.properPaddedInverse twoBProfile.rotate) 9 :=
  (four_cuts_of_heights twoBProfile.rotate twoBProfile.rotate rfl rfl (q := 9) (by omega)
    (by rw [twoBRot_span]; omega) (by decide +kernel)
    (by rw [twoBRot_span]; decide +kernel)).1.1

theorem twoB_plain_corner :
    blk (Prof.properPaddedInverse twoBProfile) 6 6 (2 + 1) 0 (Fin.last 2) *
      PowerSeries.coeff 2 jtSeries = 1 := by
  refine window_corner_one (Prof.isPaddedInverse_properPaddedInverse twoBProfile) twoB_hw
    (by simpa using twoB_cuts6) (by simpa using twoB_cuts9) ?_ ?_
  · ext x
    rw [Operators.mem_winSel_iff, natSet_image_properCol, twoB_natC]
    fin_cases x <;> decide
  · ext x
    rw [Operators.mem_winSel_iff, natSet_image_properRow, twoB_natR]
    fin_cases x <;> decide

theorem twoB_turned_corner :
    blk (Prof.properPaddedInverse twoBProfile.rotate) 6 6 (2 + 1) 0 (Fin.last 2) *
      (PowerSeries.coeff 2 jtSeries - PowerSeries.coeff 1 jtSeries ^ 2) = 1 := by
  refine window_corner_two (Prof.isPaddedInverse_properPaddedInverse twoBProfile.rotate) twoBRot_hw
    (by simpa using twoBRot_cuts6) (by simpa using twoBRot_cuts9) ?_ ?_
  · ext x
    rw [Operators.mem_winSel_iff, natSet_image_properCol, twoBRot_natC]
    fin_cases x <;> decide
  · ext x
    rw [Operators.mem_winSel_iff, natSet_image_properRow, twoBRot_natR]
    fin_cases x <;> decide

theorem twoB_readSig_plain : ReadSig (Prof.properPaddedInverse twoBProfile) (1 * 6) 2 := by
  refine ⟨by simpa using twoB_cuts9, ?_⟩
  intro h
  have e := twoB_plain_corner
  rw [h, zero_mul] at e
  exact zero_ne_one e

theorem twoB_readSig_turned : ReadSig (antiT (Prof.properPaddedInverse twoBProfile)) (1 * 6) 2 := by
  rw [← readSig_rot]
  refine ⟨by simpa using twoBRot_cuts9, ?_⟩
  intro h
  have e := twoB_turned_corner
  rw [h, zero_mul] at e
  exact zero_ne_one e

/-- **The corners of the two signatures differ.** -/
theorem twoB_corner_ne :
    blk (Prof.properPaddedInverse twoBProfile) (1 * 6) (1 * 6) (2 + 1) 0 (Fin.last 2) ≠
      blk (antiT (Prof.properPaddedInverse twoBProfile)) (1 * 6) (1 * 6) (2 + 1) 0 (Fin.last 2) := by
  intro h
  rw [← blk_rot] at h
  rw [one_mul] at h
  have e1 := twoB_plain_corner
  have e2 := twoB_turned_corner
  rw [← h] at e2
  have hc : blk (Prof.properPaddedInverse twoBProfile) 6 6 (2 + 1) 0 (Fin.last 2) *
      PowerSeries.coeff 1 jtSeries ^ 2 = 0 := by linear_combination e1 - e2
  have hne : blk (Prof.properPaddedInverse twoBProfile) 6 6 (2 + 1) 0 (Fin.last 2) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at e1; exact zero_ne_one e1
  have := (mul_eq_zero.mp hc).resolve_left hne
  exact jt_coeff_one_ne (pow_eq_zero_iff (by norm_num) |>.mp this)

/-- **A `LargestOnce` head with a signature in both reads.** -/
theorem twoB_largestOnce :
    LargestOnce (Prof.properPaddedInverse twoBProfile) (antiT (Prof.properPaddedInverse twoBProfile))
      (1 * 6) 5 := by
  refine ⟨2, by omega, by omega, Or.inl twoB_readSig_plain, ?_, ?_⟩
  · intro d' h1 h2
    exact ⟨fun h => by have := readSig_unique twoB_readSig_plain h; omega,
      fun h => by have := readSig_unique twoB_readSig_turned h; omega⟩
  · rintro ⟨-, -, h⟩
    exact twoB_corner_ne h

theorem twoB_witness_gen4 (hwz : 0 + (twoBChart.ω.width + 1) ≤ Prof.span twoBProfile + 1) :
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
  exact ribbonSelIncl_of_cases_gen4 (χ := twoBChart) (p := 6) (M' := 1) twoBChart_isProperLegalOfPitch
    twoBChart_chartOf twoBChart_isRibbon twoBProfile twoBProfile (0, 0) twoBChart_parent rfl rfl
    (by rw [hw5]; omega) (by rw [hnum1]) hwz
    (fun t h1 h2 => by
      have : t = 1 := by rw [hnum1] at h2; omega
      subst this
      rw [hw5]
      exact ⟨blk_corner_zero_of_cut _ twoB_cuts9 (by omega) (by omega),
        blk_corner_zero_of_cut _ twoB_cuts9T (by omega) (by omega)⟩)
    hF hH eF eH heF hwF heH hwH (t := 1) le_rfl (by rw [hnum1]; omega)

end SkewRestorationClock.Operators
