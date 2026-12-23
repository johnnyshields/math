/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/MixedPitchChain.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.MixedPitch
import SkewRestorationClock.Domino.VaryGFinal
import SkewRestorationClock.Domino.DominoMinimumChain

/-!
# `prop:domino-minimum` without the mixed order-two and smaller-pitch inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «The leading levels on the pitch cycle»
(`prop:domino-minimum`): `propDominoMinimum_of_inputs'` with `LemOrderTwoMixed`
(`lemOrderTwoMixed_of_pitch`) and `LemSmallerG` (`lemSmallerG`) discharged.  The inputs
left are `ThmPitch`, `LemRedSupply`, `LemJointTransfer` and `LemPrivateStep`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

theorem propDominoMinimum_of_pitch_inputs (hThm : ThmPitch) (hRS : LemRedSupply)
    (hJT : LemJointTransfer) (hStep : LemPrivateStep) : PropDominoMinimum :=
  propDominoMinimum_of_inputs' hThm (lemOrderTwoMixed_of_pitch hThm) hRS hJT
    lemSmallerG hStep

end SkewRestorationClock.Domino
