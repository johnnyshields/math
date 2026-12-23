/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2JointPairs.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.Final0

/-!
# `lem:joint-transfer` from the pair constancies

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:joint-pair`).

`lemJointTransfer_of_pairs`: `LemJointTransfer` from `ThmPitch`, `JointBluePair` (the pair shift
`eq:joint-pair` for the `B₀` data with `T ≢ w`) and `JointMid0Pair` (the same for the `S` data with
the pulse zero).  The hypotheses `JointBlueKappa` and `JointMid0Kappa` of
`lemJointTransfer_of_kappa` imply these two (`jointBluePair_of_kappa`, `jointMid0Pair_of_kappa`)
but are stronger: they are false for abstract `JointBase` data with `h < g` (a `JointBlue` datum
with `A_0 ≠ 0` and `κ_0 ≠ 0` on the class of `T`), whereas the pair shift is not refuted there.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino

/-- **`lem:joint-transfer` from `ThmPitch` and the two pair shifts.** -/
theorem lemJointTransfer_of_pairs [CharZero LambdaField] (hThm : ThmPitch) (hB : JointBluePair)
    (hM : JointMid0Pair) : LemJointTransfer :=
  lemJointTransfer_of_cores0 hThm (jointBlueCore_of_pair hB) (jointMid0Core_of_pair hM)

/-- The kappa form is the special case. -/
theorem lemJointTransfer_of_kappa_via_pairs [CharZero LambdaField] (hThm : ThmPitch)
    (hB : JointBlueKappa) (hM : JointMid0Kappa) : LemJointTransfer :=
  lemJointTransfer_of_pairs hThm (jointBluePair_of_kappa hB) (jointMid0Pair_of_kappa hM)

end SkewRestorationClock.Joint
