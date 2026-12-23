/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2JointFinal.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2JointDeltaMid
import SkewRestorationClock.Domino.PrivateEnd
import SkewRestorationClock.Domino.DominoMinimumChain

/-!
# The consumers of `lem:joint-transfer` from `ThmPitch` alone

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`).  `Joint.lemJointTransfer_of_pitch` proves `LemJointTransfer` from
`ThmPitch`; the consumers that took `LemJointTransfer` as a hypothesis take `ThmPitch` only:
`prop:domino-minimum`, `thm:fiber`, `cor:two-slot-criterion` (with `LemRedSupply` derived from
`ThmPitch`) and `lem:fixed-cost`.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing SkewRestorationClock.Operators

/-- **`prop:domino-minimum` from `ThmPitch`.** -/
theorem propDominoMinimum_of_pitch [CharZero LambdaField] (hThm : ThmPitch) :
    Domino.PropDominoMinimum :=
  propDominoMinimum_of_pitch_joint hThm (Joint.lemJointTransfer_of_pitch hThm)

/-- **`thm:fiber` from `ThmPitch`.** -/
theorem thmFiberNew_of_pitch [CharZero LambdaField] (hThm : ThmPitch) : ThmFiberNew :=
  thmFiberNew_of_pitch_joint hThm (Joint.lemJointTransfer_of_pitch hThm)

/-- **`cor:two-slot-criterion` from `ThmPitch`.** -/
theorem corTwoSlotCriterion_of_pitch [CharZero LambdaField] (hThm : ThmPitch) :
    CorTwoSlotCriterion :=
  corTwoSlotCriterion_of_pitch_joint hThm (Joint.lemJointTransfer_of_pitch hThm)

/-- **`lem:fixed-cost` from `ThmPitch`.** -/
theorem lemFixedCost_of_thmPitch [CharZero LambdaField] (hThm : ThmPitch) : Domino.LemFixedCost :=
  Domino.lemFixedCost_of_pitch hThm (Proper.lemRedSupply_of_pitch hThm)
    (Joint.lemJointTransfer_of_pitch hThm)

end SkewRestorationClock
