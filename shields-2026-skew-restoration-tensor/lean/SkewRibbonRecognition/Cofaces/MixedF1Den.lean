-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedF1Den.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedF1Den.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedF1Den.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedF1Eval
import SkewRibbonRecognition.Cofaces.LetterDenominator

/-!
# The mixed response at a denominator coordinate has an explicit denominator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:zero-matrix`): the first response
`F₁` of a mixed case-(d) landing at a denominator coordinate is a quotient `P / N` of polynomials
in the coordinates, where `N` is a power of the product of the constant coefficient `G'(0)` of the
wave-free denominator and a numerator of the constant fixed-block determinant, so `N` does not
vanish at any point where `G'(0)` and the determinant do not.

* `pointAlphabet_eq_polyLetter`: the point alphabet is the `polyLetter` of the mapped chart.
* `landingF₁_mixed_den`: `F₁ = P / N` with `N ≠ 0` and `ev N ≠ 0` at every such point.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {L : LandingData}

/-- The coefficient of `z^0` of the wave-free denominator commutes with evaluation. -/
theorem chartBaseG_coeff_zero_eval {K : Type*} [Field K] (ev : CoordPoly L →+* K) (s t : ℕ) :
    (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 =
      ev ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).coeff 0) := by
  rw [← Polynomial.coeff_map, map_chartBaseG]; rfl

/-- **The point alphabet is the `polyLetter` of the evaluated wave-free chart.** -/
theorem pointAlphabet_eq_polyLetter {K : Type*} [Field K] (ev : CoordPoly L →+* K) (s t : ℕ)
    (U' : Kˣ) (hU : ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).map ev).coeff 0
      = U') (n : ℤ) :
    pointAlphabet (fun i => ev (MvPolynomial.X i)) s t n =
      polyLetter ((chartBaseP L (fun i => (MvPolynomial.X i : CoordPoly L)) s).map ev)
        ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).map ev) U' n := by
  have := map_polyLetter (RingHom.id K)
    ((chartBaseP L (fun i => (MvPolynomial.X i : CoordPoly L)) s).map ev)
    ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).map ev) U' hU n
  simp only [RingHom.id_apply, Polynomial.map_id] at this
  rw [this]
  unfold pointAlphabet
  rw [map_chartBaseP, map_chartBaseG]
  rfl

/-- At a point with `G'(0) ≠ 0`, the determinant of the point alphabet times a power of `G'(0)`
is `ev x`, where `x` and `n` come from the localization at `G'(0)`. -/
theorem pointDet_eq (s t : ℕ) {k : ℕ} (B C : Fin k → ℤ) (x : CoordPoly L) (n : ℕ)
    (hxl : letterDetLoc (chartBaseP L (fun i => (MvPolynomial.X i : CoordPoly L)) s)
      (chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t)
      ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).coeff 0) rfl B C *
        algebraMap _ (Localization.Away
          ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).coeff 0))
          ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).coeff 0) ^ n =
      algebraMap _ (Localization.Away
        ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).coeff 0)) x)
    {K : Type*} [Field K] (ev : CoordPoly L →+* K)
    (hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0) :
    (Matrix.of fun i j => pointAlphabet (fun i => ev (MvPolynomial.X i)) s t
      (B i - C j)).det *
        ev ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).coeff 0) ^ n
      = ev x := by
  have hu : ev ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).coeff 0) ≠ 0 := by
    rw [← chartBaseG_coeff_zero_eval]; exact hG
  have hU : ((chartBaseG L (fun i => (MvPolynomial.X i : CoordPoly L)) s t).map ev).coeff 0 =
      (Units.mk0 _ hu : K) := by
    rw [Polynomial.coeff_map]; rfl
  have := letterDet_den_of_loc _ _ _ rfl B C x n hxl ev (Units.mk0 _ hu) rfl
  rw [← this]
  congr 2
  ext i j
  exact pointAlphabet_eq_polyLetter ev s t _ hU _

/-- **The mixed response at a denominator coordinate has an explicit denominator.**  Given one
point `ev₀` at which `G'(0)` and the fixed-block determinant do not vanish, `F₁ = P / N` with `N`
a power of `G'(0) · x`, and `ev N ≠ 0` at every point where `G'(0)` and the determinant do not
vanish. -/
theorem landingF₁_mixed_den (hc : L.μ.case = .d) (s t : ℕ) (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width) {K₀ : Type*} [Field K₀] (ev₀ : CoordPoly L →+* K₀)
    (hG₀ : (chartBaseG L (fun i => ev₀ (MvPolynomial.X i)) s t).coeff 0 ≠ 0)
    (hD₀ : (Matrix.of fun i j => pointAlphabet (fun i => ev₀ (MvPolynomial.X i)) s t
      (listOf (landingRows L) (landingRows L).card i -
        listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0) :
    ∃ P N : CoordPoly L, N ≠ 0 ∧
      landingF₁ L s t σ (.inr g) = algebraMap _ (CoordField (LandingCoords L)) P /
        algebraMap _ (CoordField (LandingCoords L)) N ∧
      ∀ {K : Type*} [Field K] (ev : CoordPoly L →+* K),
        (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0 →
        (Matrix.of fun i j => pointAlphabet (fun i => ev (MvPolynomial.X i)) s t
          (listOf (landingRows L) (landingRows L).card i -
            listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0 →
        ev N ≠ 0 := by
  classical
  set GX : (CoordPoly L)[X] := chartBaseG L (fun i => MvPolynomial.X i) s t
  set PX : (CoordPoly L)[X] := chartBaseP L (fun i => MvPolynomial.X i) s
  set u : CoordPoly L := GX.coeff 0
  set B₀ := listOf (landingRows L) (landingRows L).card
  set C₀ := listOf (landingColsMix L s t) (landingRows L).card
  obtain ⟨x, n, hxl⟩ := exists_letterDet_loc PX GX u rfl B₀ C₀
  have hu₀ : ev₀ u ≠ 0 := by rw [← chartBaseG_coeff_zero_eval]; exact hG₀
  have hx₀ : ev₀ x ≠ 0 := by
    rw [← pointDet_eq s t B₀ C₀ x n hxl ev₀ hG₀]; exact mul_ne_zero hD₀ (pow_ne_zero _ hu₀)
  have hu0 : u ≠ 0 := fun h => hu₀ (by rw [h, map_zero])
  have hx0 : x ≠ 0 := fun h => hx₀ (by rw [h, map_zero])
  set w : CoordPoly L := u * x with hw
  have hw0 : w ≠ 0 := mul_ne_zero hu0 hx0
  set R := Localization.Away w
  set ιR : CoordPoly L →+* R := algebraMap _ R
  have hwU : IsUnit (ιR w) := IsLocalization.Away.algebraMap_isUnit w
  have huU : IsUnit (ιR u) := isUnit_of_mul_isUnit_left (by rw [← map_mul]; exact hwU)
  have hxU : IsUnit (ιR x) := isUnit_of_mul_isUnit_right (by rw [← map_mul]; exact hwU)
  set U : Rˣ := huU.unit
  have hS0 : Submonoid.powers w ≤ nonZeroDivisors (CoordPoly L) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hw0
  have hiP : Function.Injective (algebraMap (CoordPoly L) (CoordField (LandingCoords L))) :=
    IsFractionRing.injective (CoordPoly L) _
  have hwF : IsUnit (algebraMap (CoordPoly L) (CoordField (LandingCoords L)) w) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hiP).mpr hw0)
  set f : R →+* CoordField (LandingCoords L) := IsLocalization.Away.lift w hwF
  have hfι : ∀ a, f (ιR a) = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) a :=
    fun a => IsLocalization.Away.lift_eq w hwF a
  have hf : Function.Injective f := by
    change Function.Injective (IsLocalization.lift _)
    rw [IsLocalization.lift_injective_iff (M := Submonoid.powers w)]
    intro a b
    exact ⟨fun h => congrArg _ ((IsLocalization.injective R hS0) h),
      fun h => congrArg _ (hiP h)⟩
  have hGR : ((GX.map ιR)).coeff 0 = (U : R) := by rw [Polynomial.coeff_map]; rfl
  set hR : ℤ → R := polyLetter (PX.map ιR) (GX.map ιR) U
  have e1 : f.comp ιR = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) :=
    RingHom.ext hfι
  have hfR : (fun m => f (hR m)) = landingBaseAlphabet L s t := by
    funext m
    rw [map_polyLetter f _ _ U hGR, Polynomial.map_map, Polynomial.map_map, e1,
      map_chartBaseP, map_chartBaseG]
    rfl
  have hunDet : IsUnit (Matrix.of fun i j => hR (B₀ i - C₀ j)).det := by
    have h1 := letterDet_den_of_loc PX GX u rfl B₀ C₀ x n hxl ιR U rfl
    have h2 : IsUnit ((Matrix.of fun i j => hR (B₀ i - C₀ j)).det * (ιR u) ^ n) := by
      rw [h1]; exact hxU
    exact isUnit_of_mul_isUnit_left h2
  have hDR : IsUnit (fixedBlock hR L.μ.period.toNat B₀ C₀).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff,
      show PowerSeries.constantCoeff (fixedBlock hR L.μ.period.toNat B₀ C₀).det =
        ((fixedBlock hR L.μ.period.toNat B₀ C₀).map (PowerSeries.constantCoeff (R := R))).det from
        RingHom.map_det (PowerSeries.constantCoeff (R := R)) _,
      show (fixedBlock hR L.μ.period.toNat B₀ C₀).map (PowerSeries.constantCoeff (R := R)) =
        Matrix.of fun i j => hR (B₀ i - C₀ j) from Matrix.ext fun b c' => by
          simp [fixedBlock, respSeries]]
    exact hunDet
  set a : R := PowerSeries.coeff 1 (Gen.mixedFGc hR L.μ.period.toNat B₀ C₀ σ L.δ
    (outsidePosG L.μ.E L.μ.width g)) with ha
  have hfa : f a = landingF₁ L s t σ (.inr g) := by
    have hm := Gen.map_mixedKindFc f false hR L.μ.period.toNat B₀ C₀ hDR σ L.δ
      (outsidePosG L.μ.E L.μ.width g)
    have hm' : mixedFG (fun m => f (hR m)) L.μ.period.toNat B₀ C₀ σ L.δ
        (outsidePosG L.μ.E L.μ.width g) =
        PowerSeries.map f (Gen.mixedFGc hR L.μ.period.toNat B₀ C₀ σ L.δ
          (outsidePosG L.μ.E L.μ.width g)) := by
      simp only [Gen.mixedKindFc, Bool.false_eq_true, ite_false] at hm
      exact hm
    unfold landingF₁
    rw [if_pos (isMixed_of_d hc)]
    simp only [firstResponse, Sum.elim_inr]
    rw [show landingBaseAlphabet L s t = fun m => f (hR m) from hfR.symm, hm']
    simp [ha]
  obtain ⟨m, y, hy⟩ := IsLocalization.Away.surj (S := R) (x := w) a
  refine ⟨y, w ^ m, pow_ne_zero _ hw0, ?_, ?_⟩
  · have := congrArg f hy
    rw [map_mul, map_pow, hfι, hfι, hfa] at this
    have hne : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (w ^ m) ≠ 0 :=
      (map_ne_zero_iff _ hiP).mpr (pow_ne_zero _ hw0)
    rw [map_pow] at hne ⊢
    rw [eq_div_iff hne]
    exact this
  · intro K _ ev hG hD
    have hu : ev u ≠ 0 := by rw [← chartBaseG_coeff_zero_eval]; exact hG
    have hx : ev x ≠ 0 := by
      rw [← pointDet_eq s t B₀ C₀ x n hxl ev hG]; exact mul_ne_zero hD (pow_ne_zero _ hu)
    rw [map_pow, hw, map_mul]
    exact pow_ne_zero _ (mul_ne_zero hu hx)

end SkewRibbonRecognition
