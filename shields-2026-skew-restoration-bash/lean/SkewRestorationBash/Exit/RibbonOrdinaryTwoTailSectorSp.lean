/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.NonspanningZero
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailCase

/-!
# The spanning-zero sector of an ordinary two-tail mark

Both tails are present and the native zero board
\(Z=(X_W\setminus\{s\},Y_W\setminus\{t\})\) of the mark spans.  The spanning copies of the chain
take this bundle; `spZ` fixes one connected spanning realization of the zero board.
-/

namespace SkewRestorationBash

open SkewGluing

/-- Lower tail present, upper tail present, native zero board spanning. -/
def TwoTailSectorSp (ω : MarkedInner) (s t : ℤ) : Prop :=
  s < ω.widthZ ∧ 0 < t ∧ OrdinaryZeroSpans ω.W s t

/-- A fixed connected spanning realization of the zero board. -/
noncomputable def spZ (ω : MarkedInner) (s t : ℤ) (h : OrdinaryZeroSpans ω.W s t) : Diagram :=
  Classical.choose h

theorem spZ_spec (ω : MarkedInner) (s t : ℤ) (h : OrdinaryZeroSpans ω.W s t) :
    IsConnectedSkew (spZ ω s t h) ∧ span (spZ ω s t h) = span ω.W ∧
      ordinaryFullRows (spZ ω s t h) = (ordinaryFullRows ω.W).erase s ∧
      ordinaryFullCols (spZ ω s t h) = (ordinaryFullCols ω.W).erase t :=
  Classical.choose_spec h

end SkewRestorationBash
