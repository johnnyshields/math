/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Remaining
import SkewExistenceAyb.OneShort.WiderItem

/-!
# `thm:first-mark` and `thm:connected` without the rows of `subsec:no-drop`

The `noDropRows` field of `Induction.Remaining` is `OneShort.noDropRows`.  `RemainingWithoutRows`
is `Remaining` with that field removed.
-/

namespace SkewExistenceAyb.OneShort

open SkewExistenceAyb.Induction

/-- `Induction.Remaining` without the rows at `p = Q`.  None is proved here. -/
structure RemainingWithoutRows : Prop where
  full : FullCellInputsStatement
  fullOpposite : FullOppositeInteriorStatement
  noDropRead : NoDropReadStatement
  higherTie : HigherTieStatement
  higherShort : HigherShortStatement
  higherMiddle : HigherMiddleStatement
  higherLong : HigherLongStatement
  higherFail : HigherFailStatement
  earlyPulse : SkewExistenceAyb.Boxes.EarlyPulseStatement
  endpointPulse : SkewExistenceAyb.Boxes.EndpointPulseStatement
  alignedGrid : AlignedPreparedStatement
  overhangGrid : OverhangPreparedStatement
  shortHistoryGrid : ShortHistoryPreparedStatement
  laterSmallLag : LaterSmallLagStatement

/-- The remaining statements, with the rows supplied by `noDropRows`. -/
theorem RemainingWithoutRows.toRemaining (R : RemainingWithoutRows) : Remaining :=
  { full := R.full
    fullOpposite := R.fullOpposite
    noDropRows := noDropRows
    noDropRead := R.noDropRead
    higherTie := R.higherTie
    higherShort := R.higherShort
    higherMiddle := R.higherMiddle
    higherLong := R.higherLong
    higherFail := R.higherFail
    earlyPulse := R.earlyPulse
    endpointPulse := R.endpointPulse
    alignedGrid := R.alignedGrid
    overhangGrid := R.overhangGrid
    shortHistoryGrid := R.shortHistoryGrid
    laterSmallLag := R.laterSmallLag }

/-- **`thm:first-mark`** from the remaining statements, without the rows of `subsec:no-drop`. -/
theorem firstMarkStatement_of_remaining (R : RemainingWithoutRows) :
    Classification.FirstMarkStatement :=
  Induction.firstMarkStatement_of_remaining R.toRemaining

/-- **`thm:connected`** from the remaining statements, without the rows of `subsec:no-drop`. -/
theorem connectedStatement_of_remaining (R : RemainingWithoutRows) :
    Classification.ConnectedStatement :=
  Induction.connectedStatement_of_remaining R.toRemaining

end SkewExistenceAyb.OneShort
