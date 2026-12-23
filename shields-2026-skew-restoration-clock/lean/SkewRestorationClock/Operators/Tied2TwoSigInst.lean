/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2TwoSig

/-!
# `twoChart`: a signature of span `2` in both reads, with different corners

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): at the head `t = 1` of `twoProfile` the plain board has the initial
signature `[0, 2]` with local columns `{0, 1}`, rows `{1, 2}` and the turned board (the proper board of
the half-turn) has `[0, 2]` with column `{0}`, row `{2}`; both are `ReadSig` of span `2` and the corners
differ (`two_corner_ne`), so `LargestOnce` holds without the one-read condition (`two_largestOnce`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock SkewRestorationClock.Ribbon
  SkewRestorationClock.Words

theorem twoRot_span : Prof.span twoProfile.rotate = 17 := by decide +kernel

theorem twoRot_natC : natC twoProfile.rotate = {15, 12, 10, 9, 6, 4, 3, 2} := by decide +kernel

theorem twoRot_natR : natR twoProfile.rotate = {16, 14, 11, 10, 8, 5, 4, 2} := by decide +kernel

theorem two_hw : 6 + (2 + 1) ≤ Prof.span twoProfile + 1 := by rw [twoProfile_span]; omega
theorem twoRot_hw : 6 + (2 + 1) ≤ Prof.span twoProfile.rotate + 1 := by rw [twoRot_span]; omega

theorem two_cuts6 : IsCut (Prof.properPaddedInverse twoProfile) 6 :=
  (four_cuts_of_heights twoProfile twoProfile rfl rfl (q := 6) (by omega)
    (by rw [twoProfile_span]; omega) (by decide +kernel)
    (by rw [twoProfile_span]; decide +kernel)).1.1

theorem two_cuts9 : IsCut (Prof.properPaddedInverse twoProfile) 9 :=
  (four_cuts_of_heights twoProfile twoProfile rfl rfl (q := 9) (by omega)
    (by rw [twoProfile_span]; omega) (by decide +kernel)
    (by rw [twoProfile_span]; decide +kernel)).1.1

theorem twoRot_cuts6 : IsCut (Prof.properPaddedInverse twoProfile.rotate) 6 :=
  (four_cuts_of_heights twoProfile.rotate twoProfile.rotate rfl rfl (q := 6) (by omega)
    (by rw [twoRot_span]; omega) (by decide +kernel)
    (by rw [twoRot_span]; decide +kernel)).1.1

theorem twoRot_cuts9 : IsCut (Prof.properPaddedInverse twoProfile.rotate) 9 :=
  (four_cuts_of_heights twoProfile.rotate twoProfile.rotate rfl rfl (q := 9) (by omega)
    (by rw [twoRot_span]; omega) (by decide +kernel)
    (by rw [twoRot_span]; decide +kernel)).1.1

theorem two_plain_corner :
    blk (Prof.properPaddedInverse twoProfile) 6 6 (2 + 1) 0 (Fin.last 2) *
      (PowerSeries.coeff 2 jtSeries - PowerSeries.coeff 1 jtSeries ^ 2) = 1 := by
  refine window_corner_two (Prof.isPaddedInverse_properPaddedInverse twoProfile) two_hw
    (by simpa using two_cuts6) (by simpa using two_cuts9) ?_ ?_
  · ext x
    rw [Operators.mem_winSel_iff, natSet_image_properCol, two_natC]
    fin_cases x <;> decide
  · ext x
    rw [Operators.mem_winSel_iff, natSet_image_properRow, two_natR]
    fin_cases x <;> decide

theorem two_turned_corner :
    blk (Prof.properPaddedInverse twoProfile.rotate) 6 6 (2 + 1) 0 (Fin.last 2) *
      PowerSeries.coeff 2 jtSeries = 1 := by
  refine window_corner_one (Prof.isPaddedInverse_properPaddedInverse twoProfile.rotate) twoRot_hw
    (by simpa using twoRot_cuts6) (by simpa using twoRot_cuts9) ?_ ?_
  · ext x
    rw [Operators.mem_winSel_iff, natSet_image_properCol, twoRot_natC]
    fin_cases x <;> decide
  · ext x
    rw [Operators.mem_winSel_iff, natSet_image_properRow, twoRot_natR]
    fin_cases x <;> decide

theorem two_readSig_plain : ReadSig (Prof.properPaddedInverse twoProfile) (1 * 6) 2 := by
  refine ⟨by simpa using two_cuts9, ?_⟩
  intro h
  have e := two_plain_corner
  rw [h, zero_mul] at e
  exact zero_ne_one e

theorem two_readSig_turned : ReadSig (antiT (Prof.properPaddedInverse twoProfile)) (1 * 6) 2 := by
  rw [← readSig_rot]
  refine ⟨by simpa using twoRot_cuts9, ?_⟩
  intro h
  have e := two_turned_corner
  rw [h, zero_mul] at e
  exact zero_ne_one e

/-- **The corners of the two signatures differ.** -/
theorem two_corner_ne :
    blk (Prof.properPaddedInverse twoProfile) (1 * 6) (1 * 6) (2 + 1) 0 (Fin.last 2) ≠
      blk (antiT (Prof.properPaddedInverse twoProfile)) (1 * 6) (1 * 6) (2 + 1) 0 (Fin.last 2) := by
  intro h
  rw [← blk_rot] at h
  rw [one_mul] at h
  have e1 := two_plain_corner
  have e2 := two_turned_corner
  rw [← h] at e2
  -- `c * (j2 - j1^2) = 1` and `c * j2 = 1` give `c * j1^2 = 0`
  have hc : blk (Prof.properPaddedInverse twoProfile) 6 6 (2 + 1) 0 (Fin.last 2) *
      PowerSeries.coeff 1 jtSeries ^ 2 = 0 := by linear_combination e2 - e1
  have hne : blk (Prof.properPaddedInverse twoProfile) 6 6 (2 + 1) 0 (Fin.last 2) ≠ 0 := by
    intro h0; rw [h0, zero_mul] at e2; exact zero_ne_one e2
  have := (mul_eq_zero.mp hc).resolve_left hne
  exact jt_coeff_one_ne (pow_eq_zero_iff (by norm_num) |>.mp this)

/-- **A `LargestOnce` head with a signature in both reads.** -/
theorem two_largestOnce :
    LargestOnce (Prof.properPaddedInverse twoProfile) (antiT (Prof.properPaddedInverse twoProfile))
      (1 * 6) 5 := by
  refine ⟨2, by omega, by omega, Or.inl two_readSig_plain, ?_, ?_⟩
  · intro d' h1 h2
    exact ⟨fun h => by have := readSig_unique two_readSig_plain h; omega,
      fun h => by have := readSig_unique two_readSig_turned h; omega⟩
  · rintro ⟨-, -, h⟩
    exact two_corner_ne h

end SkewRestorationClock.Operators
