/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.Alternating
import SkewExistenceAyb.Cases.FullAssembly
import SkewExistenceAyb.Cases.Later
import SkewExistenceAyb.Cases.Splits
import SkewExistenceAyb.Cases.Prepared
import SkewExistenceAyb.Wide.Assembly
import SkewExistenceAyb.Cited.Unconditional
import SkewExistenceAyb.Signal2.Statement
import SkewExistenceAyb.Boxes.Larger

/-!
# `thm:first-mark` and `thm:connected` from the remaining statements

The cited statements are proved (`Cited/`), and the seven cases of `sec:consequences` are reduced
in `Cases/`; period two of `subsec:alternating` is proved (`Signal2/`), and
`prop:two-boxes` (`Boxes/`).  What is left, for
`thm:first-mark`, is the propositions collected in `Remaining`.
-/

namespace SkewExistenceAyb.Induction

open SkewExistenceAyb.Classification

/-- The propositions from which the seven cases of `sec:consequences` follow.  None is proved. -/
structure Remaining : Prop where
  /-- `m = N`, a proper item wider than the stable step: the diagonal entries of the cells
  (`CellDiagonal`). -/
  full : FullCellInputsStatement
  /-- `m < N = n`: `sec:departures`, `sec:one-short`, `sec:last-column`. -/
  fullOpposite : FullOppositeInteriorStatement
  /-- `n ≤ m < N`, `D = Q`: `subsec:no-drop`, the rows at `p = Q` and the reading of the lists. -/
  noDropRows : NoDropRowsStatement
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

private theorem earlyEndpoint (R : Remaining) :
    EarlyChangeStatement ∧ EndpointChangeStatement :=
  SkewExistenceAyb.Boxes.early_endpoint_of R.earlyPulse R.endpointPulse
    (alignedGrid_of R.alignedGrid) (overhangGrid_of R.overhangGrid)
    (shortHistoryGrid_of R.shortHistoryGrid)

/-- **`thm:first-mark`** from the remaining statements. -/
theorem firstMarkStatement_of_remaining (R : Remaining) : FirstMarkStatement :=
  SkewExistenceAyb.Cited.firstMarkStatement_of_cases (full_of_cellInputs R.full).1
    (full_of_cellInputs R.full).2 (fullOpposite_of R.fullOpposite)
    (shorterNoDrop_of_interior (noDropInterior_of_box R.noDropRows R.noDropRead))
    (shorterDrop_of_slice (shorterDropSlice_of
      (alternating_of_signal SkewExistenceAyb.Signal2.alternatingSignal)
      (higherSlice_of R.higherTie R.higherShort R.higherMiddle R.higherLong
        R.higherFail)))
    (laterGridded_of twoBoxesProfile (earlyEndpoint R).1 (earlyEndpoint R).2
      (alignedGrid_of R.alignedGrid) (overhangGrid_of R.overhangGrid)
      (shortHistoryGrid_of R.shortHistoryGrid))
    R.laterSmallLag

/-- **`thm:connected`** from the remaining statements. -/
theorem connectedStatement_of_remaining (R : Remaining) : ConnectedStatement :=
  SkewExistenceAyb.Cited.connected (firstMarkStatement_of_remaining R)

end SkewExistenceAyb.Induction
