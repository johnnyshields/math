/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryNoTailVacant

/-!
# One-sided vacancy at a live seam

On the marked grid of an ordinary no-tail source with a live seam, the source has no row flag
at \(jp\) and no column flag at \(jp+w\), while the paired variable slots \(Y(jp)\) and
\(X(jp+w)\) carry the same port bit.  The statement `LiveSeamVacancyTransport` says that every
Schur-equal connected mate, and its half-turn, has the same two vacancies.

The cut hypotheses alone do not suffice: a connected pair of area 8 with a cut before a
coordinate and a vacant row flag there in both readings of the source has a mate with a row
flag at that coordinate.  The coupled ports and the periodic repeat of every other word are
part of the hypothesis.
-/

namespace SkewRestorationBash

open SkewGluing

/-- The word-level shape of an ordinary no-tail source on its marked grid: the grid cuts, the
two fixed zeros, the coupled variable slots, and the periodic repeat of every other word. -/
def LiveSeamSourceWords (D : Diagram) (M p w : ℕ) : Prop :=
  OrdinaryRibbonGridCuts D M p w ∧
    (∀ j : ℕ, 0 < j → j ≤ M → Xw D ((j * p : ℕ) : ℤ) = 0) ∧
    (∀ j : ℕ, j < M → Yw D ((j * p + w : ℕ) : ℤ) = 0) ∧
    (∀ j : ℕ, 0 < j → j < M → Yw D ((j * p : ℕ) : ℤ) = Xw D ((j * p + w : ℕ) : ℤ)) ∧
    (∀ j r : ℕ, 0 < j → j ≤ M → 0 < r → r < p → r ≠ w → j * p + r < span D →
      Xw D ((j * p + r : ℕ) : ℤ) = Xw D (r : ℤ) ∧ Yw D ((j * p + r : ℕ) : ℤ) = Yw D (r : ℤ))

/-- The two vacancies at the live seams of the grid. -/
def LiveSeamVacancies (D : Diagram) (M p w : ℕ) : Prop :=
  (∀ j : ℕ, 0 < j → j ≤ M → Xw D ((j * p : ℕ) : ℤ) = 0) ∧
    (∀ j : ℕ, j < M → Yw D ((j * p + w : ℕ) : ℤ) = 0)

/-- The one-sided vacancy transport at the live seams of a no-tail grid. -/
def LiveSeamVacancyTransport (M p w : ℕ) : Prop :=
  ∀ F H : Diagram, IsConnectedSkew F → IsConnectedSkew H → cellSchur F = cellSchur H →
    span F = M * p + w → 2 ≤ M → 0 < w → w < p →
    LiveSeamSourceWords F M p w → LiveSeamSourceWords (rotate F) M p w →
    LiveSeamVacancies H M p w ∧ LiveSeamVacancies (rotate H) M p w

end SkewRestorationBash
