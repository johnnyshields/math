/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.AxiomCheck
import SkewParityWord.Basic
import SkewParityWord.Compound
import SkewParityWord.Compound.Converse
import SkewParityWord.Compound.Forward
import SkewParityWord.Compound.Hop
import SkewParityWord.Compound.Phi
import SkewParityWord.Compound.Slot
import SkewParityWord.Criterion
import SkewParityWord.Degree
import SkewParityWord.Degree.SortedMonomial
import SkewParityWord.Example
import SkewParityWord.Example.Batches
import SkewParityWord.Example.OfLists
import SkewParityWord.Example.Residuals
import SkewParityWord.Intervals
import SkewParityWord.Intervals.Hops
import SkewParityWord.Intervals.Ideal
import SkewParityWord.Intervals.Reflection
import SkewParityWord.Intervals.Sorted
import SkewParityWord.Intervals.Target
import SkewParityWord.LastEven
import SkewParityWord.LastEven.Flags
import SkewParityWord.LastEven.Maximal
import SkewParityWord.LastEven.Residual
import SkewParityWord.Layers
import SkewParityWord.Layers.Deletions
import SkewParityWord.Layers.Disp
import SkewParityWord.Layers.Equal
import SkewParityWord.Layers.Ideal
import SkewParityWord.Layers.Instances
import SkewParityWord.Layers.LastBlock
import SkewParityWord.Layers.MaxSum
import SkewParityWord.Layers.Paths
import SkewParityWord.Layers.Prefix
import SkewParityWord.Layers.Residual
import SkewParityWord.Layers.Rows
import SkewParityWord.Layers.Runs
import SkewParityWord.Minor
import SkewParityWord.Minor.Instance
import SkewParityWord.Minor.Target
import SkewParityWord.Schur
import SkewParityWord.Schur.CompleteHomOnes
import SkewParityWord.Schur.Connected
import SkewParityWord.Schur.Dictionary
import SkewParityWord.Schur.Independence
import SkewParityWord.Schur.Occupied
import SkewParityWord.Schur.RowsDiagram
import SkewParityWord.SchurCriterion
import SkewParityWord.SignedLastEven
import SkewParityWord.SignedLastEven.Cast
import SkewParityWord.SignedLastEven.Defs
import SkewParityWord.SignedLastEven.Dictionary
import SkewParityWord.SignedLastEven.Family
import SkewParityWord.SignedLastEven.Instance
import SkewParityWord.SignedLastEven.Linear
import SkewParityWord.SignedLastEven.Residual
import SkewParityWord.SignedLastEven.Slots
import SkewParityWord.SignedLastEven.Vacancy

/-!
# A parity-word criterion for equality of skew Schur functions

Formalizes `shields-2026-skew-parity-word.tex`.  This file re-exports every module of the
development.
-/
