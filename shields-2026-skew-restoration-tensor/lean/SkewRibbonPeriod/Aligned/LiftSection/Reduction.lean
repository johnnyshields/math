-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/Reduction.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/Reduction.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/Reduction.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CappedCore
import SkewRibbonPeriod.Aligned.NoncellComposite

/-!
# The core lift is the noncell realization

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`).

The core lift `NoncellCoreLift` quantifies over every noncell zero-offset configuration together
with the capped core quotient `eq:capped-core-quotient`, and asks for a connected `J` with
`s_E = s_{J ∘_η U}`.  The realization `NoncellRealization` asks, for the same configurations, for a
connected `J` with `P = ± s_J`.  `realization_closing` turns the second into the first, since
`Φ_η(P) = L s_E` and `Φ_η(s_J) = 𝓝_η(J) s_{J ∘_η U}` compare two connected primes against low
normalizers.  So the single remaining content of the core lift is the identity `P = ± s_J`
(the section argument), with `J` the diagram built from the core lists.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The core lift follows from the realization of `P`: the capped core quotient is not needed. -/
theorem noncellCoreLift_of_realization (h : NoncellRealization) : NoncellCoreLift := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc η₀ _ _ _ _ _ J₀ _ _ _
  obtain ⟨J, hJ, hPJ⟩ := h n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc
  exact ⟨J, hJ, (realization_closing hyp hdata hJ hPJ).1⟩

/-- **The empty-mark branch of `prop:noncell-realization`** (statement): the fine mark has width
`u = 0`, and the section `eq:empty-section` realizes `P`. -/
def EmptyNoncellRealization : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → u = 0 →
    CanonicalRealization P

/-- **The positive-mark branch of `prop:noncell-realization`** (statement): the fine mark has
width `u > 0` with coincident phases, and the section `eq:positive-section` realizes `P`. -/
def PositiveNoncellRealization : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' → 0 < u →
    CanonicalRealization P

/-- The realization splits by the width of the fine mark. -/
theorem noncellRealization_of_branches (he : EmptyNoncellRealization)
    (hp : PositiveNoncellRealization) : NoncellRealization := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc
  rcases Nat.eq_zero_or_pos u with h0 | h0
  · exact he n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc h0
  · exact hp n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc h0

/-- The core lift follows from the two branches. -/
theorem noncellCoreLift_of_branches (he : EmptyNoncellRealization)
    (hp : PositiveNoncellRealization) : NoncellCoreLift :=
  noncellCoreLift_of_realization (noncellRealization_of_branches he hp)

end SkewRibbonPeriod
