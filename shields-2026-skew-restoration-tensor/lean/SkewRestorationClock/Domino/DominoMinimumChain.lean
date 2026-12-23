/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/DominoMinimumChain.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.DominoMinimumFinal
import SkewRestorationClock.Domino.OrderedScalar4
import SkewRestorationClock.Domino.CopyCuts
import SkewRestorationClock.Domino.VaryRegular
import SkewRestorationClock.Domino.CollectiveMixed
import SkewRestorationClock.Domino.FixedCost
import SkewRestorationClock.Domino.HeadCut
import SkewRestorationClock.Domino.ActiveRow
import SkewRestorationClock.Domino.PrivateStep

/-!
# `prop:domino-minimum` from `thm:pitch` and the named statements

`propDominoMinimum_of_statements` instantiates `propDominoMinimum_of`: the generating case uses
`lemSmaller_of_chain` with `OrderedStep` (`orderedStep_of_pitch''`), `Ceiling`
(`ceiling_of_pitch`, `ceilCopy_of_pitch`) and `RegularVaries` (`regularVaries_of`), all from
`ThmPitch`; `lem:order-two` is `lemOrderTwo` from `ThmPitch` and its mixed case.

The inputs left are `ThmPitch`, `LemOrderTwoMixed`, `LemActiveRow` and the five statements of
`sec:proper-subgroup`: `LemRedSupply`, `LemFixedCost`, `LemJointTransfer`, `LemSmallerG`,
`LemPrivateStep`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

theorem propDominoMinimum_of_statements (hThm : ThmPitch) (hM : LemOrderTwoMixed)
    (hAct : LemActiveRow) (hRS : LemRedSupply) (hFC : LemFixedCost) (hJT : LemJointTransfer)
    (hSm : LemSmallerG) (hStep : LemPrivateStep) : PropDominoMinimum :=
  propDominoMinimum_of (lemOrderTwo hThm hM)
    (lemSmaller_of_chain hThm blueReachBound (orderedStep_of_pitch'' hThm)
      (ceiling_of_pitch hThm (orderedStep_of_pitch'' hThm) (ceilCopy_of_pitch hThm))
      (smallerFromRegular_of (regularVaries_of hThm)))
    hAct (nonGenerating_false hRS hFC hJT hSm hStep) hThm

/-- **`prop:domino-minimum`** with `lem:fixed-cost` replaced by its derivation `lemFixedCost_of`:
the inputs are `ThmPitch`, `LemOrderTwoMixed`, `LemActiveRow`, `LemRedSupply`,
`LemJointTransfer`, `LemSmallerG`, `LemPrivateStep`, `LemHeadCut`, `LemReachPrivate` and
`LemCopyReach`. -/
theorem propDominoMinimum_of_inputs (hThm : ThmPitch) (hM : LemOrderTwoMixed)
    (hAct : LemActiveRow) (hRS : LemRedSupply) (hJT : LemJointTransfer) (hSm : LemSmallerG)
    (hStep : LemPrivateStep) (hHC : LemHeadCut) (hRP : LemReachPrivate) (hCR : LemCopyReach) :
    PropDominoMinimum :=
  propDominoMinimum_of_statements hThm hM hAct hRS (lemFixedCost_of hRS hJT hHC hRP hCR) hJT hSm
    hStep

/-- **`lem:fixed-cost` from `lem:red-supply` and `lem:joint-transfer`**: the head cut, the reach
beyond the head and `lem:component-copy` at the greatest reach are proved. -/
theorem lemFixedCost_of_pitch (hThm : ThmPitch) (hRS : LemRedSupply) (hJT : LemJointTransfer) :
    LemFixedCost :=
  lemFixedCost_of hRS hJT lemHeadCut_of lemReachPrivate_of (lemCopyReach_of hThm)

/-- **`prop:domino-minimum`**: the inputs are `ThmPitch`, `LemOrderTwoMixed`, `LemActiveRow`,
`LemRedSupply`, `LemJointTransfer`, `LemSmallerG` and `LemPrivateStep`. -/
theorem propDominoMinimum_of_core (hThm : ThmPitch) (hM : LemOrderTwoMixed)
    (hAct : LemActiveRow) (hRS : LemRedSupply) (hJT : LemJointTransfer) (hSm : LemSmallerG)
    (hStep : LemPrivateStep) : PropDominoMinimum :=
  propDominoMinimum_of_statements hThm hM hAct hRS (lemFixedCost_of_pitch hThm hRS hJT) hJT hSm
    hStep

/-- **`prop:domino-minimum`** with the positive active row supplied by `lem:leading`: the inputs are
`ThmPitch`, `LemOrderTwoMixed`, `LemRedSupply`, `LemJointTransfer`, `LemSmallerG` and
`LemPrivateStep`. -/
theorem propDominoMinimum_of_inputs' (hThm : ThmPitch) (hM : LemOrderTwoMixed)
    (hRS : LemRedSupply) (hJT : LemJointTransfer) (hSm : LemSmallerG)
    (hStep : LemPrivateStep) : PropDominoMinimum :=
  propDominoMinimum_of_core hThm hM lemActiveRow_of hRS hJT hSm hStep

/-- **`prop:domino-minimum`** with the replacement step derived from the one-sided period criterion:
the inputs are `ThmPitch`, `LemOrderTwoMixed`, `LemRedSupply`, `LemJointTransfer`, `LemSmallerG` and
`LemPrivatePeriod` (`prop:private-period` for the four individual lists). -/
theorem propDominoMinimum_of_period (hThm : ThmPitch) (hM : LemOrderTwoMixed)
    (hRS : LemRedSupply) (hJT : LemJointTransfer) (hSm : LemSmallerG)
    (hPP : LemPrivatePeriod) : PropDominoMinimum :=
  propDominoMinimum_of_inputs' hThm hM hRS hJT hSm
    (lemPrivateStep_of hThm (lemFixedCost_of_pitch hThm hRS hJT) hPP)

end SkewRestorationClock.Domino
