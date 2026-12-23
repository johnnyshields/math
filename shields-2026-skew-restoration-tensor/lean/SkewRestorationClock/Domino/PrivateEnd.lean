/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateEnd.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateConsumers
import SkewRestorationClock.Proper.RedSupplyFinal
import SkewRestorationClock.Proper.JointPrivate
import SkewRestorationClock.Domino.JointMidData

/-!
# `prop:domino-minimum`, `thm:fiber`, `cor:two-slot-criterion` from `ThmPitch` and `LemJointTransfer`

With `LemPrivatePeriod` proved (`Compensation.lemPrivatePeriod`) and `LemRedSupply` derived from
`ThmPitch` (`Proper.lemRedSupply_of_pitch`), the remaining inputs of the three consumers are
`ThmPitch` and `LemJointTransfer`.  `LemJointTransfer` is in turn reduced to `ThmPitch`, the gridded
increments of the two tests (`JointIncrementVanishes`, for `JointBlue` and `JointMid`) and the one-ended
classes (`JointOneEnded`, `JointOneEndedMid`), by `lemJointTransfer_of_inputs` with `jointMidRead_of_ctx`.

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing SkewRestorationClock.Operators

/-- **`prop:domino-minimum` from `ThmPitch` and `LemJointTransfer`.** -/
theorem propDominoMinimum_of_pitch_joint (hThm : ThmPitch) (hJT : Domino.LemJointTransfer) :
    Domino.PropDominoMinimum :=
  propDominoMinimum_final hThm (Proper.lemRedSupply_of_pitch hThm) hJT

/-- **`thm:fiber` from `ThmPitch` and `LemJointTransfer`.** -/
theorem thmFiberNew_of_pitch_joint (hThm : ThmPitch) (hJT : Domino.LemJointTransfer) :
    ThmFiberNew :=
  thmFiberNew_final hThm (Proper.lemRedSupply_of_pitch hThm) hJT

/-- **`cor:two-slot-criterion` from `ThmPitch` and `LemJointTransfer`.** -/
theorem corTwoSlotCriterion_of_pitch_joint (hThm : ThmPitch) (hJT : Domino.LemJointTransfer) :
    CorTwoSlotCriterion :=
  corTwoSlotCriterion_final hThm (Proper.lemRedSupply_of_pitch hThm) hJT

/-- **`LemJointTransfer` from `ThmPitch`, the increments and the one-ended classes** (the
midpoint read `JointMidRead` is derived from `ThmPitch`). -/
theorem lemJointTransfer_of_increments (hThm : ThmPitch)
    (hIncB : ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField),
      Domino.JointBlue p q g D w h x T L U F A → Domino.JointIncrementVanishes p g w h T L F A)
    (hIncS : ∀ (p q g D w h x : ℕ) (T : ℤ) (L U : ℕ) (F A : ℕ → ℤ → LambdaField)
      (Rhs : ℤ → ℤ → LambdaField),
      Domino.JointMid p q g D w h x T L U F A Rhs → Proper.JointMidIncrementVanishes p g w h T L F A)
    (hOneB : Proper.JointOneEnded) (hOneS : Proper.JointOneEndedMid) : Domino.LemJointTransfer :=
  Proper.lemJointTransfer_of_inputs hThm (Domino.jointMidRead_of_ctx hThm) hIncB hIncS hOneB hOneS

end SkewRestorationClock
