/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.MixedF1Eval
import SkewRibbonRecognition.Cofaces.MixedValueRow

/-!
# The mixed denominator response is linear in the outside coordinates at every good point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data` and `ph:mixed-native`:
a mixed first response `F_{1, G_a} = ∑_b A_{a b} x_{G_b} + β`, with rational `GG` row `A_{a b}` and
an outside-constant intercept `β = P_β / Q`, evaluates at every good point `c` of every field to
`∑_b A_{a b} c_{G_b} + P_β(c) / Q(c)`.

* `mixed_GG_linear_point`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {L : LandingData}

/-- **The mixed value is the linear form of the rational `GG` row plus the intercept.** -/
theorem mixed_GG_linear_point (hc : L.μ.case = .d) (s t : ℕ) (σ : Fin (landingRows L).card)
    (a : OutsideG L.μ.E L.μ.width) (q : OutsideG L.μ.E L.μ.width → ℚ)
    (Pβ Q : CoordPoly L) (hQ : Q ≠ 0)
    (hF : landingF₁ L s t σ (.inr a) =
      ∑ b, (q b : CoordField (LandingCoords L)) *
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (MvPolynomial.X (landingGC L b)) +
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) Pβ /
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) Q)
    {K : Type*} [Field K] (ev : CoordPoly L →+* K)
    (hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0)
    (hD : (Matrix.of fun i j => pointAlphabet (fun i => ev (MvPolynomial.X i)) s t
      (listOf (landingRows L) (landingRows L).card i -
        listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0)
    (hevQ : ev Q ≠ 0) :
    mixedPointValue (fun i => ev (MvPolynomial.X i)) s t σ a =
      ∑ b, ev (algebraMap ℚ (CoordPoly L) (q b)) * ev (MvPolynomial.X (landingGC L b)) +
        ev Pβ / ev Q := by
  have hinj : Function.Injective
      (algebraMap (CoordPoly L) (CoordField (LandingCoords L))) :=
    IsFractionRing.injective _ _
  have hQ' : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) Q ≠ 0 :=
    fun h => hQ (hinj (by rw [h, map_zero]))
  have hc' : ∀ x : ℚ, algebraMap (CoordPoly L) (CoordField (LandingCoords L))
      (algebraMap ℚ (CoordPoly L) x) = (x : CoordField (LandingCoords L)) := fun x =>
    congrArg (fun f => f x) <| RingHom.ext_rat
      ((algebraMap (CoordPoly L) (CoordField (LandingCoords L))).comp
        (algebraMap ℚ (CoordPoly L))) (Rat.castHom _)
  set p : CoordPoly L := (∑ b, algebraMap ℚ (CoordPoly L) (q b) * MvPolynomial.X (landingGC L b))
    * Q + Pβ with hp
  have hpq : landingF₁ L s t σ (.inr a) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) p /
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) Q := by
    rw [hF, hp, map_add, map_mul, map_sum, add_div, mul_div_assoc, div_self hQ', mul_one]
    simp only [map_mul, hc']
  have h := landingF₁_mixed_eval hc s t σ a ev hG hD p Q hpq hQ
  rw [hp, map_add, map_mul, map_sum] at h
  simp only [map_mul] at h
  apply mul_right_cancel₀ hevQ
  rw [h, add_mul, div_mul_cancel₀ _ hevQ]
