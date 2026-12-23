/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2B20Inputs.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bUnique
import SkewRestorationClock.Compensation.Comp2B20Diff
import SkewRestorationClock.Compensation.Comp2WindowGen

/-!
# The first-row and start inputs of the initial inclusions at the `N = 20b` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:unique-end`).

The inputs `hrP`, `hrM`, `hrS`, `hrT` of `b20_incl_unique` are the corner `L[3, 5] = 0` of the
four heads at the window `s = 3`, and `hst` is the equality of the start indicators of the windows
`3` and `0` of the mate (`start_eq_gen`, with the columns and rows of `b20Mate` in `[3, 5]` and
`[0, 2]`).

* `b20_hrP`, `b20_hrM`, `b20_hrS`, `b20_hrT`: the first-row vanishing of the four heads.
* `b20_start_eq`: the start indicators.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows Matrix PowerSeries

theorem b20_hrP (hm : Prof.span b20Mate = Prof.span b20Partner)
    {CH IH : Finset (Fin (Prof.span b20Partner + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span b20Partner) jtSeries) (b20LH hm) CH IH)
    {e : CH ≃ IH}
    (he : ∀ c d : CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((e c : Fin (Prof.span b20Partner + 1)) : ℕ) < ((e d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Partner + 1)) : ℕ)) :
    ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow he hweak hH b20_hws
        (b20LH_cuts hm).1 (b20LH_cuts hm).2.1).L 0 y = 0 :=
  ofWindow_row_zero he hweak hH b20_hws _ _ (by
    unfold b20LH; rw [blk_castBoard b20Mate hm]; exact b20Mate_corner_zero.1)

theorem b20_hrM (hm : Prof.span b20Mate = Prof.span b20Partner)
    {CH IH : Finset (Fin (Prof.span b20Partner + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span b20Partner) jtSeries) (b20LH hm) CH IH)
    {e : CH ≃ IH}
    (he : ∀ c d : CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((e c : Fin (Prof.span b20Partner + 1)) : ℕ) < ((e d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Partner + 1)) : ℕ)) :
    ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono e he) (turnPair_weak e hweak)
        (board_antiT hH (b20LH_sel hm hH).1 (b20LH_sel hm hH).2).1 b20_hws
        (b20LH_cuts hm).2.2.1 (b20LH_cuts hm).2.2.2).L 0 y = 0 :=
  ofWindow_row_zero _ _ _ b20_hws _ _ (by
    unfold b20LH; rw [blk_antiT_castBoard b20Mate hm]; exact b20Mate_corner_zero.2)

theorem b20_hrS {eF : b20C ≃ b20I}
    (heF : ∀ c d : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) <
        ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hwF : ∀ c : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ)) :
    ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF (Prof.isPaddedInverse_properPaddedInverse b20Partner) b20_hws
        b20Partner_cuts.1 b20Partner_cuts.2.2.1).L 0 y = 0 :=
  ofWindow_row_zero _ _ _ b20_hws _ _ b20Partner_corner_zero.1

theorem b20_hrT {eF : b20C ≃ b20I}
    (heF : ∀ c d : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) <
      (d : Fin (Prof.span b20Partner + 1)) →
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ) <
        ((eF d : Fin (Prof.span b20Partner + 1)) : ℕ))
    (hwF : ∀ c : b20C, ((c : Fin (Prof.span b20Partner + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span b20Partner + 1)) : ℕ)) :
    ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT (Prof.isPaddedInverse_properPaddedInverse b20Partner)
          (Prof.properPadded_zero_notMem b20Partner)
          (Prof.properPadded_last_notMem b20Partner)).1
        b20_hws b20Partner_cuts.2.2.2.2.1 b20Partner_cuts.2.2.2.2.2.2).L 0 y = 0 :=
  ofWindow_row_zero _ _ _ b20_hws _ _ b20Partner_corner_zero.2

/-- The columns and rows of the mate in the windows `[3, 5]` and `[0, 2]`. -/
theorem b20Mate_startHyps : StartHyps b20Mate := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [b20Mate_cols]; interval_cases j <;> simp
  · rw [b20Mate_rows]; interval_cases j <;> simp
  · rw [b20Mate_cols]; interval_cases j <;> simp
  · rw [b20Mate_rows]; interval_cases j <;> simp

/-- **The start indicators of the windows `3` and `0` of the mate agree** at every irreducible
color. -/
theorem b20_start_eq {m' : ℕ} (hm' : Prof.span b20Mate = m')
    {CH IH : Finset (Fin (m' + 1))}
    (hH : IsPaddedInverse (mulMat m' jtSeries) (castBoard b20Mate hm') CH IH) {e : CH ≃ IH}
    (he : ∀ c d : CH, ((c : Fin (m' + 1)) : ℕ) < (d : Fin (m' + 1)) →
      ((e c : Fin (m' + 1)) : ℕ) < ((e d : Fin (m' + 1)) : ℕ))
    (hweak : ∀ c : CH, ((c : Fin (m' + 1)) : ℕ) ≤ ((e c : Fin (m' + 1)) : ℕ))
    (hws : 3 + (2 + 1) ≤ m' + 1) (hw0 : 0 + (2 + 1) ≤ m' + 1)
    (c3 : IsCut (castBoard b20Mate hm') 3) (c6 : IsCut (castBoard b20Mate hm') (3 + (2 + 1)))
    (c0 : IsCut (castBoard b20Mate hm') 0) (c0' : IsCut (castBoard b20Mate hm') (0 + (2 + 1)))
    {s : Lambda} (hs : Irreducible s) (l : ℕ) :
    (HeadBoard.ofWindow he hweak hH hws c3 c6).start s l =
      (HeadBoard.ofWindow he hweak hH hw0 c0 c0').start s l :=
  start_eq_gen b20Mate_startHyps hm' hH he hweak hws hw0 c3 c6 c0 c0' hs l

end SkewRestorationClock.Cell
