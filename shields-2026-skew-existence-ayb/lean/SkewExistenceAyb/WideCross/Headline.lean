/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.WideCross.Full
import SkewExistenceAyb.OneShort.RemainingNoRows

/-!
# `thm:first-mark` and `thm:connected` without the full first total

The two cases `m = N` of `sec:consequences` are `Induction.full_cases`, and the rows at `p = Q` of
`subsec:no-drop` are `OneShort.noDropRows`.  `RemainingWithoutFull` is `Induction.Remaining` with
both fields removed.
-/

namespace SkewExistenceAyb.WideCross

open SkewExistenceAyb.Induction SkewExistenceAyb.Classification

/-- `Induction.Remaining` without the full first total and the rows at `p = Q`.  None is proved
here. -/
structure RemainingWithoutFull : Prop where
  /-- `m < N = n`: `sec:departures`, `sec:one-short`, `sec:last-column`. -/
  fullOpposite : FullOppositeInteriorStatement
  /-- `n ≤ m < N`, `D = Q`: `subsec:no-drop`, the reading of the lists. -/
  noDropRead : NoDropReadStatement
  /-- `n ≤ m < N`, `D < Q`, period above two: the tie, the grid and its failure. -/
  higherTie : HigherTieStatement
  higherShort : HigherShortStatement
  higherMiddle : HigherMiddleStatement
  higherLong : HigherLongStatement
  higherFail : HigherFailStatement
  /-- `m < n < N`, `q₀ ≤ D`: the ranges on the grid of `prop:two-boxes`. -/
  earlyPulse : SkewExistenceAyb.Boxes.EarlyPulseStatement
  endpointPulse : SkewExistenceAyb.Boxes.EndpointPulseStatement
  alignedGrid : AlignedPreparedStatement
  overhangGrid : OverhangPreparedStatement
  shortHistoryGrid : ShortHistoryPreparedStatement
  /-- `m < n < N`, `D < q₀`. -/
  laterSmallLag : LaterSmallLagStatement

private theorem twoBoxesProfile : TwoBoxesProfileStatement := by
  intro N FM EB F B pair h m n Q t D q₀ mn nN lose data p l W L
  rcases SkewExistenceAyb.Boxes.twoBoxes N FM EB F B pair h m n Q t D q₀ mn nN lose data p l W L
    with c | ⟨P, _, φ, G, prof⟩
  · exact Or.inl c
  · exact Or.inr ⟨P, φ, G, prof⟩

/-- **`thm:first-mark`** from the remaining statements, without the full first total. -/
theorem firstMarkStatement_of_remaining (R : RemainingWithoutFull) : FirstMarkStatement := by
  have early := SkewExistenceAyb.Boxes.early_endpoint_of R.earlyPulse R.endpointPulse
    (alignedGrid_of R.alignedGrid) (overhangGrid_of R.overhangGrid)
    (shortHistoryGrid_of R.shortHistoryGrid)
  exact SkewExistenceAyb.Cited.firstMarkStatement_of_cases full_cases.1 full_cases.2
    (fullOpposite_of R.fullOpposite)
    (shorterNoDrop_of_interior
      (noDropInterior_of_box SkewExistenceAyb.OneShort.noDropRows R.noDropRead))
    (shorterDrop_of_slice (shorterDropSlice_of
      (alternating_of_signal SkewExistenceAyb.Signal2.alternatingSignal)
      (higherSlice_of R.higherTie R.higherShort R.higherMiddle R.higherLong
        R.higherFail)))
    (laterGridded_of twoBoxesProfile early.1 early.2
      (alignedGrid_of R.alignedGrid) (overhangGrid_of R.overhangGrid)
      (shortHistoryGrid_of R.shortHistoryGrid))
    R.laterSmallLag

/-- **`thm:connected`** from the remaining statements, without the full first total. -/
theorem connectedStatement_of_remaining (R : RemainingWithoutFull) : ConnectedStatement :=
  SkewExistenceAyb.Cited.connected (firstMarkStatement_of_remaining R)

/-- The statements of `OneShort.RemainingWithoutRows` other than `full`. -/
theorem _root_.SkewExistenceAyb.OneShort.RemainingWithoutRows.toWithoutFull
    (R : SkewExistenceAyb.OneShort.RemainingWithoutRows) : RemainingWithoutFull :=
  { fullOpposite := R.fullOpposite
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

end SkewExistenceAyb.WideCross
