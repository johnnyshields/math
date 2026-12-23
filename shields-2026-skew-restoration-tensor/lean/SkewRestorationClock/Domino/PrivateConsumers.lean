/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PrivateConsumers.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PrivateFinal
import SkewRestorationClock.Domino.TwoSlotFiber

/-!
# The consumers of `prop:private-period` with `LemPrivatePeriod` discharged

`Compensation.lemPrivatePeriod` removes the hypothesis `LemPrivatePeriod` from `propDominoMinimum_of_period`
(`prop:domino-minimum`), `thmFiberNew_of_period_inputs` (`thm:fiber`) and
`corTwoSlotCriterion_of_period_inputs` (`cor:two-slot-criterion`).

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing

/-- **`prop:domino-minimum`** from `ThmPitch`, `LemRedSupply`, `LemJointTransfer`; `lem:order-two`,
`lem:smaller` and `prop:private-period` are proved. -/
theorem propDominoMinimum_final (hThm : ThmPitch) (hRS : Domino.LemRedSupply)
    (hJT : Domino.LemJointTransfer) : Domino.PropDominoMinimum :=
  Domino.propDominoMinimum_of_period hThm (Domino.lemOrderTwoMixed_of_pitch hThm) hRS hJT
    Domino.lemSmallerG Compensation.lemPrivatePeriod

/-- **`thm:fiber`** from `ThmPitch`, `LemRedSupply`, `LemJointTransfer`. -/
theorem thmFiberNew_final (hThm : ThmPitch) (hRS : Domino.LemRedSupply)
    (hJT : Domino.LemJointTransfer) : ThmFiberNew :=
  thmFiberNew_of_period_inputs hThm hRS hJT Compensation.lemPrivatePeriod

/-- **`cor:two-slot-criterion`** from `ThmPitch`, `LemRedSupply`, `LemJointTransfer`. -/
theorem corTwoSlotCriterion_final (hThm : ThmPitch) (hRS : Domino.LemRedSupply)
    (hJT : Domino.LemJointTransfer) : CorTwoSlotCriterion :=
  corTwoSlotCriterion_of_period_inputs hThm hRS hJT Compensation.lemPrivatePeriod

end SkewRestorationClock
