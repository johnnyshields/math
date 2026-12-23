-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedValueRational.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedValueRational.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedValueRational.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedF1Agree

/-!
# An outside-constant mixed value is a quotient of non-outside polynomials

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): if the mixed response at a denominator
coordinate is independent of the outside coordinates, then at every point `c` over a field with
`G'(0) ≠ 0` and nonvanishing constant fixed-block determinant its value is `p(c) / q(c)` for
polynomials `p`, `q` with no outside variable and `q(c) ≠ 0`.

* `mixedPointValue_rational`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

/-- **The value at a good point is a quotient of non-outside polynomials.** -/
theorem mixedPointValue_rational {L : LandingData} (hc : L.μ.case = .d) (s t : ℕ)
    (σ : Fin (landingRows L).card) (g : OutsideG L.μ.E L.μ.width)
    (h : OutsideConstant L s t σ (.inr g)) {K : Type*} [Field K] [Algebra ℚ K]
    (c : LandingCoords L → K)
    (hG : (chartBaseG L c s t).coeff 0 ≠ 0)
    (hD : (Matrix.of fun i j => pointAlphabet c s t
      (listOf (landingRows L) (landingRows L).card i -
        listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0) :
    ∃ p q : CoordPoly L, (∀ j ∈ outsideCoordSet L, j ∉ p.vars ∧ j ∉ q.vars) ∧
      MvPolynomial.aeval c q ≠ 0 ∧
      mixedPointValue c s t σ g * MvPolynomial.aeval c q = MvPolynomial.aeval c p := by
  classical
  set ev : CoordPoly L →+* K := (MvPolynomial.aeval c : CoordPoly L →ₐ[ℚ] K).toRingHom with hev
  have hevX : (fun i => ev (MvPolynomial.X i)) = c := by
    funext i; simp [hev]
  have hevp : ∀ p : CoordPoly L, ev p = MvPolynomial.aeval c p := fun p => rfl
  rw [← hevX] at hG hD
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
    obtain ⟨c', hc'⟩ := hqN
    intro h0
    apply hNev ev hG hD
    rw [hc', map_mul, h0, zero_mul]
  have h1 := landingF₁_mixed_eval hc s t σ g ev hG hD p q hrep hq0
  rw [hevX] at h1
  exact ⟨p, q, hv, hqev, h1⟩

end SkewRibbonRecognition
