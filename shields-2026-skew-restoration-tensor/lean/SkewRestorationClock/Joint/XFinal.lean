/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/XFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.XBlueMain
import SkewRestorationClock.Joint.XExc
import SkewRestorationClock.Joint.IncMid

/-!
# `lem:joint-transfer`: the `B₀` core from lift independence at a gridded first argument

`JointBlueGridded`: for every `JointBlue` datum with `T ≢ w (mod g)`, `GriddedLift` (the combination
`∑_a (F̄_a(u) + F̄_a(v)) A_a(y)`, `y, u ≡ w`, `v ≡ T`, is independent of the lift of `y`).  It is the
only named input of `jointBlueCore_of_gridded` and `jointOneEnded_of_gridded`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

/-- **Lift independence at a gridded first argument**, for every `B₀` datum with `T ≢ w`. -/
def JointBlueGridded : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
    JointBlue p q g D w h x T L U F A → ¬ T ≡ (w : ℤ) [ZMOD g] → GriddedLift p g w T L F A

theorem jointBluePair_of_gridded [CharZero LambdaField] (hX : JointBlueGridded) : JointBluePair := by
  intro p q g D w h x T L U F A d hT
  have b := d.base
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos b.hDp b.hp
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD hDpos
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  exact JointBlue.pairShift_of_gridded d hg hhwg hT (hX p q g D w h x T L U F A d hT)

theorem jointBlueCore_of_gridded [CharZero LambdaField] (hX : JointBlueGridded) : JointBlueCore :=
  jointBlueCore_of_pair (jointBluePair_of_gridded hX)

theorem jointOneEnded_of_gridded [CharZero LambdaField] (hX : JointBlueGridded) :
    Proper.JointOneEnded :=
  jointOneEnded_of_pair (jointBluePair_of_gridded hX)


/-- **The shift on the exceptional reaches**, for every `B₀` datum with `T ≢ w`: the smallest named
input of the one-ended class (`shiftExc`; for `g ≤ h` it reduces to `shiftExc'`, the reaches
`T + a ≡ w` only, by `JointBlue.exc_of_exc'`). -/
def JointBlueExc : Prop :=
  ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
    JointBlue p q g D w h x T L U F A → ¬ T ≡ (w : ℤ) [ZMOD g] → shiftExc p g D w h T L F A

theorem jointBluePair_of_exc [CharZero LambdaField] (hX : JointBlueExc) : JointBluePair := by
  intro p q g D w h x T L U F A d hT
  have b := d.base
  have hDpos : 0 < D := Nat.pos_of_dvd_of_pos b.hDp b.hp
  have hg : 0 < g := Nat.pos_of_dvd_of_pos b.hgD hDpos
  have hhwg : (h : ℤ) ≡ w [ZMOD g] :=
    Int.modEq_iff_dvd.2 ((Int.natCast_dvd_natCast.2 b.hgD).trans b.dvd_w_sub_h)
  exact JointBlue.pairShift_of_shift d hg hhwg hT
    (JointBlue.shift_of_exc d hhwg (hX p q g D w h x T L U F A d hT))

theorem jointBlueCore_of_exc [CharZero LambdaField] (hX : JointBlueExc) : JointBlueCore :=
  jointBlueCore_of_pair (jointBluePair_of_exc hX)

end SkewRestorationClock.Joint
