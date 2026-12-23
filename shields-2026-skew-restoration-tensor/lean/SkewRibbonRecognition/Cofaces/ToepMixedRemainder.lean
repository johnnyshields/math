-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedRemainder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedRemainder.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedRemainder.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedBlockHyps
import SkewRibbonRecognition.Cofaces.ToepMixedSecondPoint

/-!
# The `ϑ`-remainder of the mixed second response as a polynomial fraction

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:vanishing`: the remainder
`fineMap F₂ - fineMap(∂_ϑ F₁) · coeff₁(returnedTail)` is `p₂ / q₂` with `p₂, q₂` polynomials in the
landing coordinates, where `q₂ = Q₁(ϑ) Q₂(ϑ)` for the denominators `Q₁, Q₂ ∈ ℚ[X]` of `F₂` and of
`∂_ϑ F₁` in the clock, so that `q₂` does not vanish at a point whose clock value is transcendental.

* `coeff_one_returnedTail`.
* `mixed_remainder_rep`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgTMR2 {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData}

theorem coeff_one_returnedTail (hM : 1 ≤ L.M) :
    PowerSeries.coeff 1 (returnedTail L) = landingR L 1 := by
  unfold returnedTail
  rw [map_sum, Finset.sum_eq_single 1]
  · rw [PowerSeries.coeff_C_mul_X_pow, if_pos rfl]
  · intro b _ hb
    rw [PowerSeries.coeff_C_mul_X_pow, if_neg (Ne.symm hb)]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) h

/-- The polynomial in the landing coordinates attached to a polynomial in the fine clock. -/
noncomputable def clockPoly (L : LandingData) (c : FineCoords L) (R : ℚ[X]) : CoordPoly L :=
  Polynomial.eval₂ (MvPolynomial.C : ℚ →+* CoordPoly L) (MvPolynomial.X (fineEmb L c)) R

theorem algebraMap_clockPoly (c : FineCoords L) (R : ℚ[X]) :
    algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (clockPoly L c R) =
      R.eval₂ (Rat.castHom (CoordField (LandingCoords L))) (coordElt (fineEmb L c)) :=
  eval₂_coordElt_eq (ι := LandingCoords L) (fineEmb L c) R

theorem fineMap_eval₂ (c : FineCoords L) (R : ℚ[X]) :
    fineMap L (R.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt c)) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (clockPoly L c R) := by
  rw [algebraMap_clockPoly, Polynomial.hom_eval₂, fineMap_coordElt]
  have : (fineMap L).comp (Rat.castHom (CoordField (FineCoords L))) =
      Rat.castHom (CoordField (LandingCoords L)) := RingHom.ext_rat _ _
  rw [this]

theorem ev_clockPoly {K : Type*} [Field K] [CharZero K] (ev : CoordPoly L →+* K) (c : FineCoords L)
    (R : ℚ[X]) :
    ev (clockPoly L c R) = R.eval₂ (Rat.castHom K) (ev (MvPolynomial.X (fineEmb L c))) := by
  unfold clockPoly
  rw [Polynomial.hom_eval₂]
  have : ev.comp (MvPolynomial.C : ℚ →+* CoordPoly L) = Rat.castHom K := RingHom.ext_rat _ _
  rw [this]

/-- **The remainder as a polynomial fraction.** -/
theorem mixed_remainder_rep (hM : 1 ≤ L.M) (c : FineCoords L) (F₂ G : CoordField (FineCoords L))
    (P₁ Q₁ P₂ Q₂ : ℚ[X])
    (hQ₁ : Q₁.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt c) ≠ 0)
    (hQ₂ : Q₂.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt c) ≠ 0)
    (h₁ : F₂ * Q₁.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt c) =
      P₁.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt c))
    (h₂ : G * Q₂.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt c) =
      P₂.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt c)) :
    ∃ p₂ q₂ : CoordPoly L, q₂ ≠ 0 ∧
      fineMap L F₂ - fineMap L G * PowerSeries.coeff 1 (returnedTail L) =
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) p₂ /
          algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q₂ ∧
      ∀ {K : Type*} [Field K] [CharZero K] (ev : CoordPoly L →+* K),
        ev q₂ = Q₁.eval₂ (Rat.castHom K) (ev (MvPolynomial.X (fineEmb L c))) *
          Q₂.eval₂ (Rat.castHom K) (ev (MvPolynomial.X (fineEmb L c))) := by
  have hiP : Function.Injective (algebraMap (CoordPoly L) (CoordField (LandingCoords L))) :=
    IsFractionRing.injective (CoordPoly L) _
  have hA1 : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (clockPoly L c Q₁) ≠ 0 := by
    rw [← fineMap_eval₂]; exact (map_ne_zero_iff _ (fineMap L).injective).mpr hQ₁
  have hA2 : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (clockPoly L c Q₂) ≠ 0 := by
    rw [← fineMap_eval₂]; exact (map_ne_zero_iff _ (fineMap L).injective).mpr hQ₂
  have e1 : fineMap L F₂ * algebraMap (CoordPoly L) (CoordField (LandingCoords L))
      (clockPoly L c Q₁) = algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (clockPoly L c P₁) := by
    rw [← fineMap_eval₂, ← fineMap_eval₂, ← map_mul, h₁]
  have e2 : fineMap L G * algebraMap (CoordPoly L) (CoordField (LandingCoords L))
      (clockPoly L c Q₂) = algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (clockPoly L c P₂) := by
    rw [← fineMap_eval₂, ← fineMap_eval₂, ← map_mul, h₂]
  refine ⟨clockPoly L c P₁ * clockPoly L c Q₂ -
      clockPoly L c P₂ * clockPoly L c Q₁ * MvPolynomial.X (.inr (.inr (.inr 1))),
    clockPoly L c Q₁ * clockPoly L c Q₂, ?_, ?_, ?_⟩
  · intro h0
    have := congrArg (algebraMap (CoordPoly L) (CoordField (LandingCoords L))) h0
    rw [map_mul, map_zero] at this
    exact mul_ne_zero hA1 hA2 this
  · rw [coeff_one_returnedTail hM]
    have hR : landingR L 1 = algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (MvPolynomial.X (.inr (.inr (.inr 1)))) := rfl
    rw [hR]
    have hF : fineMap L F₂ = algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (clockPoly L c P₁) / algebraMap (CoordPoly L) (CoordField (LandingCoords L))
          (clockPoly L c Q₁) := by
      rw [eq_div_iff hA1]; exact e1
    have hG : fineMap L G = algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (clockPoly L c P₂) / algebraMap (CoordPoly L) (CoordField (LandingCoords L))
          (clockPoly L c Q₂) := by
      rw [eq_div_iff hA2]; exact e2
    rw [hF, hG]
    simp only [map_sub, map_mul]
    field_simp
  · intro K _ _ ev
    rw [map_mul, ev_clockPoly, ev_clockPoly]

/-- **The remainder of two clock monomials is a polynomial** (denominator `1`), so it never
vanishes at a point for lack of a nonzero clock. -/
theorem mixed_remainder_monomial (hM : 1 ≤ L.M) (c : FineCoords L)
    (F₂ G : CoordField (FineCoords L)) (c₂ c₁ : ℚ) (m₂ m₁ : ℕ)
    (h₂ : F₂ = (c₂ : CoordField (FineCoords L)) * coordElt c ^ m₂)
    (h₁ : G = (c₁ : CoordField (FineCoords L)) * coordElt c ^ m₁) :
    ∃ p₂ q₂ : CoordPoly L, q₂ ≠ 0 ∧
      fineMap L F₂ - fineMap L G * PowerSeries.coeff 1 (returnedTail L) =
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) p₂ /
          algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q₂ ∧
      ∀ {K : Type*} [Field K] [CharZero K] (ev : CoordPoly L →+* K), ev q₂ = 1 := by
  have hone : ∀ c : FineCoords L, (1 : ℚ[X]).eval₂ (Rat.castHom (CoordField (FineCoords L)))
      (coordElt c) = 1 := fun c => by simp
  have hmon : ∀ (a : ℚ) (m : ℕ), (C a * X ^ m : ℚ[X]).eval₂
      (Rat.castHom (CoordField (FineCoords L))) (coordElt c) =
        (a : CoordField (FineCoords L)) * coordElt c ^ m := fun a m => by simp
  obtain ⟨p₂, q₂, hq, hr, hev⟩ := mixed_remainder_rep hM c F₂ G (C c₂ * X ^ m₂) 1 (C c₁ * X ^ m₁) 1
    (by rw [hone]; exact one_ne_zero) (by rw [hone]; exact one_ne_zero)
    (by rw [hone, hmon, mul_one, h₂]) (by rw [hone, hmon, mul_one, h₁])
  refine ⟨p₂, q₂, hq, hr, fun {K} _ _ ev => ?_⟩
  rw [hev ev]
  simp

/-- A nonzero polynomial does not vanish at a transcendental element. -/
theorem eval₂_ne_zero_of_transcendental {K : Type*} [Field K] [CharZero K] (x : K)
    (hx : Transcendental ℚ x) (Q : ℚ[X]) (hQ : Q ≠ 0) :
    Q.eval₂ (Rat.castHom K) x ≠ 0 := by
  intro h
  apply hQ
  apply transcendental_iff_injective.mp hx
  rw [map_zero]
  rw [Polynomial.aeval_def]
  convert h using 2

end SkewRibbonRecognition
