/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.PrivateEnd
import SkewRestorationClock.Joint.Final0

/-!
# `prop:domino-minimum`, `thm:fiber`, `cor:two-slot-criterion` from `ThmPitch` and the two `κ_0 = 0` inputs

`Joint.lemJointTransfer_of_kappa` reduces `LemJointTransfer` to `ThmPitch`, `JointBlueKappa` and
`JointMid0Kappa`; with `LemPrivatePeriod` proved and `LemRedSupply` derived from `ThmPitch`, these
are the only inputs of the three consumers.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing SkewRestorationClock.Operators

/-- **`prop:domino-minimum` from `ThmPitch`, `JointBlueKappa`, `JointMid0Kappa`.** -/
theorem propDominoMinimum_of_pitch_kappa [CharZero LambdaField] (hThm : ThmPitch)
    (hB : Joint.JointBlueKappa) (hM : Joint.JointMid0Kappa) : Domino.PropDominoMinimum :=
  propDominoMinimum_of_pitch_joint hThm (Joint.lemJointTransfer_of_kappa hThm hB hM)

/-- **`thm:fiber` from `ThmPitch`, `JointBlueKappa`, `JointMid0Kappa`.** -/
theorem thmFiberNew_of_pitch_kappa [CharZero LambdaField] (hThm : ThmPitch)
    (hB : Joint.JointBlueKappa) (hM : Joint.JointMid0Kappa) : ThmFiberNew :=
  thmFiberNew_of_pitch_joint hThm (Joint.lemJointTransfer_of_kappa hThm hB hM)

/-- **`cor:two-slot-criterion` from `ThmPitch`, `JointBlueKappa`, `JointMid0Kappa`.** -/
theorem corTwoSlotCriterion_of_pitch_kappa [CharZero LambdaField] (hThm : ThmPitch)
    (hB : Joint.JointBlueKappa) (hM : Joint.JointMid0Kappa) : CorTwoSlotCriterion :=
  corTwoSlotCriterion_of_pitch_joint hThm (Joint.lemJointTransfer_of_kappa hThm hB hM)

end SkewRestorationClock
