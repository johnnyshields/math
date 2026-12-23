-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ZeroReaderLinks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ZeroReaderLinks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ZeroReaderLinks.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ResponseCoface
import SkewRibbonRecognition.Cofaces.ResponseCoface2Reduced

/-!
# Outside-constant response entries are specialization invariant

Formalizes the passage, used by the response-to-coface links of
`shields-2026-skew-ribbon-recognition.tex` (`ph:zero-matrix`, `ph:ordinary-zero`), from a response
entry that is independent of the outside coordinates (`OutsideConstant`, a vanishing derivative in
each outside coordinate) to an entry that is unchanged when the outside coordinates are replaced by
arbitrary polynomial values.

* `outsideConstant_reduced`: an outside-constant response entry is a quotient of polynomials in the
  coordinates of the landing involving no outside coordinate.
* `outsideConstant_specialize`: for every substitution fixing the non-outside coordinates the
  entry is the quotient of the substituted numerator and denominator, with nonzero substituted
  denominator.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial SkewRibbonRecognition.Comparison

/-- The set of outside coordinates of a landing inside its coordinate type. -/
def outsideCoordSet (L : LandingData) : Set (LandingCoords L) :=
  Set.range (Sum.elim (landingPC L) (landingGC L))

/-- An outside-constant response entry is a quotient of polynomials involving no outside
coordinate. -/
theorem outsideConstant_reduced {L : LandingData} {s t : ℕ} {σ : Fin (landingRows L).card}
    {i : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width}
    (h : OutsideConstant L s t σ i) :
    ∃ p q : MvPolynomial (LandingCoords L) ℚ, q ≠ 0 ∧
      landingF₁ L s t σ i = algebraMap _ (CoordField (LandingCoords L)) p /
        algebraMap _ (CoordField (LandingCoords L)) q ∧
      ∀ k ∈ outsideCoordSet L, k ∉ p.vars ∧ k ∉ q.vars := by
  refine exists_reduced_of_partialField_eq_zero (outsideCoordSet L) ?_
  rintro k ⟨j, rfl⟩
  have := h j
  rcases j with p | g <;> simpa [outsideDer] using this

/-- **Specialization invariance of an outside-constant response entry.** -/
theorem outsideConstant_specialize {L : LandingData} {s t : ℕ} {σ : Fin (landingRows L).card}
    {i : OutsideP L.μ.E L.μ.width ⊕ OutsideG L.μ.E L.μ.width}
    (h : OutsideConstant L s t σ i) :
    ∃ p q : MvPolynomial (LandingCoords L) ℚ, q ≠ 0 ∧
      landingF₁ L s t σ i = algebraMap _ (CoordField (LandingCoords L)) p /
        algebraMap _ (CoordField (LandingCoords L)) q ∧
      ∀ φ : MvPolynomial (LandingCoords L) ℚ →ₐ[ℚ] MvPolynomial (LandingCoords L) ℚ,
        (∀ j, j ∉ outsideCoordSet L → φ (X j) = X j) →
          φ q ≠ 0 ∧ landingF₁ L s t σ i =
            algebraMap _ (CoordField (LandingCoords L)) (φ p) /
              algebraMap _ (CoordField (LandingCoords L)) (φ q) := by
  refine partialField_eq_zero_specialize (outsideCoordSet L) ?_
  rintro k ⟨j, rfl⟩
  have := h j
  rcases j with p | g <;> simpa [outsideDer] using this

end SkewRibbonRecognition
