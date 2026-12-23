/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2JointHard.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2JointPairs

/-!
# `lem:joint-transfer`: the pair shift is proved when `κ_0 = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:joint-pair`).

The pair shift `JointBluePair` (`JointMid0Pair`) holds for every datum with `T ≢ w (mod g)` whose
red mean `κ_0 = mbar p g (F 0)` vanishes on the class of `T`, in particular when `g ≤ h`
(`Joint.kappa_zero`).  The hard cases are the data with `h < g` and `κ_0 ≠ 0` on the class of `T`:
`JointBluePairHard`, `JointMid0PairHard`.  `lemJointTransfer_of_hard` is `LemJointTransfer` from
`ThmPitch` and these two.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Proper

/-- The `B₀` pair shift for the data with `h < g`, `T ≢ w` and `κ_0 ≠ 0` on the class of `T`. -/
def JointBluePairHard : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
    JointBlue p q g D w h x T L U F A → ¬ T ≡ (w : ℤ) [ZMOD g] → h < g →
      ¬ (∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0) → pairShift 0 p g D h T L F A

/-- The `S` pair shift (pulse zero) for the data with `h < g`, `T ≢ w` and `κ_0 ≠ 0`. -/
def JointMid0PairHard : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField) (Rhs : ℤ → ℤ → LambdaField),
    JointMid0 p q g D w h x T L U F A Rhs → ¬ T ≡ (w : ℤ) [ZMOD g] → h < g →
      ¬ (∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0) → pairShift 0 p g D h T L F A

theorem jointBluePair_of_hard [CharZero LambdaField] (hH : JointBluePairHard) : JointBluePair := by
  intro p q g D w h x T L U F A d hT
  have b := d.base
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD (Nat.pos_of_dvd_of_pos b.hDp b.hp)
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  by_cases hκ : ∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0
  · exact JointBlue.pairShift_of_shift d hg hhwg hT (JointBlue.shift_of_exc d hhwg
      (JointBlue.shiftExc_of_kappa d hhwg hT hκ))
  · by_cases hgh : g ≤ h
    · exact absurd (jointBlueKappa_of_le d hgh hT) hκ
    · exact hH p q g D w h x T L U F A d hT (not_le.mp hgh) hκ

theorem jointMid0Pair_of_hard [CharZero LambdaField] (hH : JointMid0PairHard) : JointMid0Pair := by
  intro p q g D w h x T L U F A Rhs d hT
  have b := d.base
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD (Nat.pos_of_dvd_of_pos b.hDp b.hp)
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  by_cases hκ : ∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0
  · exact JointMid0.pairShift_of_kappa d hg hhwg hT hκ
  · by_cases hgh : g ≤ h
    · exact absurd (fun v hv => kappa_zero b hg hgh (fun h1 => hT (hv.symm.trans h1))) hκ
    · exact hH p q g D w h x T L U F A Rhs d hT (not_le.mp hgh) hκ

/-- **`lem:joint-transfer` from `ThmPitch` and the pair shifts of the data with `h < g` and
`κ_0 ≠ 0`.** -/
theorem lemJointTransfer_of_hard [CharZero LambdaField] (hThm : ThmPitch)
    (hB : JointBluePairHard) (hM : JointMid0PairHard) : LemJointTransfer :=
  lemJointTransfer_of_pairs hThm (jointBluePair_of_hard hB) (jointMid0Pair_of_hard hM)

end SkewRestorationClock.Joint
