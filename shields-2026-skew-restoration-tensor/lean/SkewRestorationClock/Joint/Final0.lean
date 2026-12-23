/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Joint/Final0.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Joint.Step0
import SkewRestorationClock.Joint.XKappa

/-!
# `lem:joint-transfer` from `ThmPitch` and the two `κ_0 = 0` inputs

`lemJointTransfer_of_kappa`: `LemJointTransfer` from `ThmPitch`, `JointBlueKappa` (`κ_0 = 0` for the
`B₀` data with `T ≢ w`) and `JointMid0Kappa` (the same for the `S` data with the pulse zero).  The
context sides (`jointBlue_of_ctx`, `jointMidRead0_of_ctx`), the increments and all one-ended
arguments are proved.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewRestorationClock.Domino SkewRestorationClock.Operators

theorem lemJointTransfer_of_kappa [CharZero LambdaField] (hThm : ThmPitch) (hB : JointBlueKappa)
    (hM : JointMid0Kappa) : LemJointTransfer :=
  lemJointTransfer_of_cores0 hThm (jointBlueCore_of_kappa hB) (jointMid0Core_of_kappa hM)

end SkewRestorationClock.Joint
