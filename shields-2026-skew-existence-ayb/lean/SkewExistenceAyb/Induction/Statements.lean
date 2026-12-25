/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Oriented
import SkewExistenceAyb.Classification.Statements

/-!
# The reductions of the oriented induction: statements

Formalizes the statements of `lem:maximal` and `lem:losses` of
`shields-2026-skew-existence-ayb.tex` (`sec:induction`), and the statements of the companion
results their proofs cite.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification

/-! ### Cited results of the companion paper -/

/-- Fixed-mark faithfulness (`skew-restoration-clock`, `FaithfulComposition`). -/
def FaithfulCompositionStatement : Prop :=
  ∀ ω : MarkedInner, ω.IsLegal → ∀ D D' : Diagram, IsConnectedSkew D → IsConnectedSkew D' →
    cellSchur (ω.compose D) = cellSchur (ω.compose D') → cellSchur D = cellSchur D'

/-- Reconstruction at a given pitch (`skew-restoration-clock`, `ThmPitch`). -/
def PitchStatement : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
    ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      (diagramVariesSet H p).card = 2 ∧
      ∃ χ' : Chart, IsProperLegalOfPitch χ' p ∧ χ'.IsChartOf H ∧
        χ'.ω.width = χ.ω.width ∧ span χ'.D = span χ.D ∧ span χ'.ω.E = p + χ.ω.width ∧
        2 ≤ χ'.D.card ∧ χ'.D.card < F.card ∧ 2 ≤ χ'.ω.E.card ∧ χ'.ω.E.card < F.card

/-! ### The reductions -/

/-- `lem:maximal`, the lag and divisibility clauses: a connected nonrotation pair `A`, `B` of span
at most `N`, with a proper chart on `A`, has under `F_{<N}` a reading `T` of `B` and a common
template at a pitch `f` whose other lag is below `f`, the aligned lag being a multiple of `f`.
The clause on the two ordered outers is not included. -/
def MaximalPitchStatement (N : ℕ) : Prop :=
  ∀ (A B : Diagram) (h : IsNonrotationPair A B), span A ≤ N → FirstMarkBelow N →
    (∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) →
    ∃ (T : Diagram) (hT : IsConnectedSkew T) (f : ℕ), (T = B ∨ T = rotate B) ∧ 2 ≤ f ∧
      f ≤ span A / 2 ∧ CommonTemplate f A T ∧ LagLt h.left (isConnectedSkew_rotate hT) f ∧
      ∀ i, uA hT i ≠ uA h.left i → (∀ j < i, uA hT j = uA h.left j) → f ∣ i

/-- The losses of `B` against `A`: the occupied labeled positions of `A` absent from `B`. -/
def losses (A B : Diagram) : Finset (Label × ℕ) :=
  (({.X, .Y} : Finset Label) ×ˢ Finset.range (span A + 1)).filter fun v =>
    support (wordX A) (wordY A) v.1 v.2 = 1 ∧ support (wordX B) (wordY B) v.1 v.2 = 0

/-- `lem:losses`: under `F_{<N}`, a nonrotation pair of span `N` with at most two losses in one of
the two readings satisfies the oriented conclusion. -/
def LossesStatement (N : ℕ) : Prop :=
  FirstMarkBelow N → ∀ (F G : Diagram) (h : IsNonrotationPair F G), span F = N →
    (∃ B : Diagram, (B = G ∨ B = rotate G) ∧ (losses F B).card ≤ 2) →
    OrientedConclusion F G h.left

end SkewExistenceAyb.Induction
