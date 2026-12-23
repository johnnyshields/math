-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedF1Agree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedF1Agree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedF1Agree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedF1Den
import SkewRibbonRecognition.Cofaces.ResponseCoface2Reduced

/-!
# Outside-constant mixed values agree at every pair of good points

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:zero-matrix`): if the mixed response
at a denominator coordinate is independent of the outside coordinates, its value at two points
that agree off the outside coordinates agree, whenever `G'(0)` and the constant fixed-block
determinant do not vanish at either.  The reduced denominator of the response divides the explicit
denominator of `landingF₁_mixed_den`, so no further nonvanishing is needed.

* `mixedPointValue_eq_of_agree'`: the statement.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {L : LandingData}

/-- **Two good points agreeing off the outside coordinates give equal values.** -/
theorem mixedPointValue_eq_of_agree' (hc : L.μ.case = .d) (s t : ℕ)
    (σ : Fin (landingRows L).card) (g : OutsideG L.μ.E L.μ.width)
    (h : OutsideConstant L s t σ (.inr g)) {K : Type*} [Field K] (ev ev' : CoordPoly L →+* K)
    (hag : ∀ j, j ∉ outsideCoordSet L → ev (MvPolynomial.X j) = ev' (MvPolynomial.X j))
    (hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0)
    (hG' : (chartBaseG L (fun i => ev' (MvPolynomial.X i)) s t).coeff 0 ≠ 0)
    (hD : (Matrix.of fun i j => pointAlphabet (fun i => ev (MvPolynomial.X i)) s t
      (listOf (landingRows L) (landingRows L).card i -
        listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0)
    (hD' : (Matrix.of fun i j => pointAlphabet (fun i => ev' (MvPolynomial.X i)) s t
      (listOf (landingRows L) (landingRows L).card i -
        listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0) :
    mixedPointValue (fun i => ev (MvPolynomial.X i)) s t σ g =
      mixedPointValue (fun i => ev' (MvPolynomial.X i)) s t σ g := by
  classical
  set a := landingF₁ L s t σ (.inr g) with ha
  have hpd : ∀ k ∈ outsideCoordSet L, partialField k a = 0 := by
    rintro k ⟨j, rfl⟩
    have := h j
    rcases j with p | g <;> simpa [outsideDer] using this
  set p := IsFractionRing.num (MvPolynomial (LandingCoords L) ℚ) a with hp
  set q : CoordPoly L :=
    (IsFractionRing.den (MvPolynomial (LandingCoords L) ℚ) a : CoordPoly L) with hq
  have hq0 : q ≠ 0 := nonZeroDivisors.ne_zero (IsFractionRing.den _ a).2
  have hrel : IsRelPrime p q := IsFractionRing.num_den_reduced _ a
  have hrep : a = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) p /
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q :=
    (IsFractionRing.mk'_num_den' (MvPolynomial (LandingCoords L) ℚ) a).symm
  have hv : ∀ j ∈ outsideCoordSet L, j ∉ p.vars ∧ j ∉ q.vars := fun j hj =>
    notMem_vars_num_den (hpd j hj)
  obtain ⟨P, N, hN0, hPN, hNev⟩ := landingF₁_mixed_den hc s t σ g ev hG hD
  have hiP : Function.Injective (algebraMap (CoordPoly L) (CoordField (LandingCoords L))) :=
    IsFractionRing.injective (CoordPoly L) _
  have hqne : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q ≠ 0 :=
    (map_ne_zero_iff _ hiP).mpr hq0
  have hNne : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) N ≠ 0 :=
    (map_ne_zero_iff _ hiP).mpr hN0
  have hcross : p * N = P * q := by
    apply hiP
    rw [map_mul, map_mul]
    have := hrep.symm.trans hPN
    rw [div_eq_div_iff hqne hNne] at this
    exact this
  have hqN : q ∣ N := by
    have : q ∣ p * N := ⟨P, by rw [hcross, mul_comm]⟩
    exact hrel.symm.dvd_of_dvd_mul_left this
  have hqev : ev q ≠ 0 := by
    obtain ⟨c, hc'⟩ := hqN
    intro h0
    apply hNev ev hG hD
    rw [hc', map_mul, h0, zero_mul]
  have hqev' : ev' q ≠ 0 := by
    have hq' : ev q = ev' q := ringHom_apply_eq_of_agree ev ev' q fun j hj =>
      hag j (fun hjo => (hv j hjo).2 hj)
    rwa [← hq']
  have hp1 : ev p = ev' p := ringHom_apply_eq_of_agree ev ev' p fun j hj =>
    hag j (fun hjo => (hv j hjo).1 hj)
  have hq1 : ev q = ev' q := ringHom_apply_eq_of_agree ev ev' q fun j hj =>
    hag j (fun hjo => (hv j hjo).2 hj)
  have h1 := landingF₁_mixed_eval hc s t σ g ev hG hD p q hrep hq0
  have h2 := landingF₁_mixed_eval hc s t σ g ev' hG' hD' p q hrep hq0
  rw [← hq1, ← hp1] at h2
  exact mul_right_cancel₀ hqev (h1.trans h2.symm)

end SkewRibbonRecognition
