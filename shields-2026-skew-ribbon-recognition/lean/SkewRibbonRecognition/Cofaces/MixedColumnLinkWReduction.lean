/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedF1Eval

/-!
# Non-constancy of the mixed response from two points

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): the reduction of "the mixed first
response at a denominator coordinate is not outside-constant" to two field-valued points.

* `not_outsideConstant_of_two_points`: if an injective ring map `ev` and a second ring map `ev'`
  agree on every non-outside coordinate, both satisfy the two nonvanishing conditions, and the
  mixed point values at `ev` and `ev'` differ, then the response is not outside-constant.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {L : LandingData}

theorem not_outsideConstant_of_two_points (hc : L.μ.case = .d) (s t : ℕ)
    (σ : Fin (landingRows L).card) (g : OutsideG L.μ.E L.μ.width) {K : Type*} [Field K]
    (ev ev' : CoordPoly L →+* K) (hinj : Function.Injective ev)
    (hag : ∀ j, j ∉ outsideCoordSet L → ev (MvPolynomial.X j) = ev' (MvPolynomial.X j))
    (hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0)
    (hG' : (chartBaseG L (fun i => ev' (MvPolynomial.X i)) s t).coeff 0 ≠ 0)
    (hD : (Matrix.of fun i j => pointAlphabet (fun i => ev (MvPolynomial.X i)) s t
      (listOf (landingRows L) (landingRows L).card i -
        listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0)
    (hD' : (Matrix.of fun i j => pointAlphabet (fun i => ev' (MvPolynomial.X i)) s t
      (listOf (landingRows L) (landingRows L).card i -
        listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0)
    (hne : mixedPointValue (fun i => ev (MvPolynomial.X i)) s t σ g ≠
      mixedPointValue (fun i => ev' (MvPolynomial.X i)) s t σ g) :
    ¬ OutsideConstant L s t σ (.inr g) := by
  intro h
  obtain ⟨q, hq, hall⟩ := mixedPointValue_eq_of_agree hc s t σ g h
  have hqev : ev q ≠ 0 := fun h0 => hq (hinj (by rw [h0, map_zero]))
  exact hne (hall ev ev' hag hqev hG hG' hD hD')

end SkewRibbonRecognition
