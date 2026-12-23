/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2JointGridded.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2JointHard

/-!
# `lem:joint-transfer`: the `B₀` hard cases from lift independence at a gridded argument

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:midpoint`, `eq:joint-increment`, `eq:joint-pair`).

`JointBlueGriddedHard`: `GriddedLift` (the combination `∑_a (F̄_a(u) + F̄_a(v)) A_a(y)`, `y, u ≡ w`,
`v ≡ T`, is independent of the lift of `y`) for the `B₀` data with `h < g`, `T ≢ w` and `κ_0 ≠ 0` on
the class of `T`.  `jointBluePairHard_of_gridded`: it gives `JointBluePairHard` (through
`JointBlue.pairShift_of_gridded`: `GriddedLift.mul` at `t = D / g`, `Ahigh` and `exc_coef_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Proper

/-- Lift independence at a gridded first argument for the `B₀` data with `h < g`, `T ≢ w` and
`κ_0 ≠ 0` on the class of `T`. -/
def JointBlueGriddedHard : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
    JointBlue p q g D w h x T L U F A → ¬ T ≡ (w : ℤ) [ZMOD g] → h < g →
      ¬ (∀ v : ℤ, v ≡ T [ZMOD g] → mbar p g (F 0) v = 0) → GriddedLift p g w T L F A

theorem jointBluePairHard_of_gridded [CharZero LambdaField] (hX : JointBlueGriddedHard) :
    JointBluePairHard := by
  intro p q g D w h x T L U F A d hT hhg hκ
  have b := d.base
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD (Nat.pos_of_dvd_of_pos b.hDp b.hp)
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  exact JointBlue.pairShift_of_gridded d hg hhwg hT (hX p q g D w h x T L U F A d hT hhg hκ)

/-- **`lem:joint-transfer` from `ThmPitch`, lift independence for the `B₀` hard cases and the
`S` pair shift of the hard cases.** -/
theorem lemJointTransfer_of_gridded_hard [CharZero LambdaField] (hThm : ThmPitch)
    (hB : JointBlueGriddedHard) (hM : JointMid0PairHard) : LemJointTransfer :=
  lemJointTransfer_of_hard hThm (jointBluePairHard_of_gridded hB) hM

end SkewRestorationClock.Joint
