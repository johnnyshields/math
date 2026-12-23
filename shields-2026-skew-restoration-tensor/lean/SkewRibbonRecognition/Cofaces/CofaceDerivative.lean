-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceDerivative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceDerivative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceDerivative.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordGen

/-!
# The derivative of a right coframe along a derivation of the letter field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`): the pair step differentiates the
coframe relation of `ph:coface-data` along an outside denominator coordinate.

* `cofaceGK_derivative_relation`: for a `ℚ`-derivation `D` of the letter field, the coframe
  coordinates `G_j` satisfy
  `∑_j h_{ρ_i - γ_j} D G_j = -D h_{ρ_i} - ∑_j D h_{ρ_i - γ_j} G_j`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Gen

variable {K : Type*} [Field K] [Algebra ℚ K] (hk : ℤ → K)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)

include hdetK in
/-- **The derivative of the coframe relation.** -/
theorem cofaceGK_derivative_relation (D : Derivation ℚ K K) {n : ℕ} (Q : Profile n) (i : Fin n) :
    ∑ j, hk (properRows Q i - properCols Q j) * D (cofaceGK hk Q j) =
      -D (hk (properRows Q i)) - ∑ j, D (hk (properRows Q i - properCols Q j)) * cofaceGK hk Q j := by
  have h := congrArg D (cofaceGK_relation hk hdetK Q i)
  rw [map_neg, map_sum] at h
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h
  have : ∑ x, (hk (properRows Q i - properCols Q x) * D (cofaceGK hk Q x)) +
      ∑ x, (cofaceGK hk Q x * D (hk (properRows Q i - properCols Q x))) = -D (hk (properRows Q i)) := h
  have e : ∀ x, cofaceGK hk Q x * D (hk (properRows Q i - properCols Q x)) =
      D (hk (properRows Q i - properCols Q x)) * cofaceGK hk Q x := fun x => mul_comm _ _
  simp only [e] at this
  linear_combination this

end Gen

end SkewRibbonRecognition
