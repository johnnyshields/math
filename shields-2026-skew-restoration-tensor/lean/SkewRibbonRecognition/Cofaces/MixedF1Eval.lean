-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedF1Eval.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedF1Eval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedF1Eval.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BaseSpecMixed
import SkewRibbonRecognition.Cofaces.ChartSpecialization
import SkewRibbonRecognition.Comparison.LandingMixed4Gen
import SkewRibbonRecognition.Comparison.LandingStageC2Zero
import SkewRibbonRecognition.Completion.ZeroReaderLinks

/-!
# Evaluating the mixed response at a field-valued point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`): the first response `F₁` of a mixed
case-(d) landing at a denominator coordinate, evaluated at a point of a field.

* `pointAlphabet`, `mixedPointValue`: the wave-free alphabet at a point `c` of a field, and the
  value `-[u¹] Θ` of the mixed response computed there.
* `landingF₁_mixed_eval`: if `landingF₁ = p / q` in the coordinate field and the constant
  coefficient of `G'` and the determinant of the constant fixed block do not vanish at the point,
  then `mixedPointValue · q(c) = p(c)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {L : LandingData}

/-- The polynomial ring of the coordinates. -/
abbrev CoordPoly (L : LandingData) := MvPolynomial (LandingCoords L) ℚ

/-- The wave-free alphabet `P' / G'` of the landing chart at a point `c` of a field. -/
noncomputable def pointAlphabet {K : Type*} [Field K] (c : LandingCoords L → K) (s t : ℕ) :
    ℤ → K := fun n =>
  if n < 0 then 0 else
    PowerSeries.coeff n.toNat ((chartBaseP L c s : PowerSeries K) *
      (chartBaseG L c s t : PowerSeries K)⁻¹)

/-- The value at the point `c` of the first response at a denominator coordinate, computed in
the field. -/
noncomputable def mixedPointValue {K : Type*} [Field K] (c : LandingCoords L → K) (s t : ℕ)
    (σ : Fin (landingRows L).card) (g : OutsideG L.μ.E L.μ.width) : K :=
  PowerSeries.coeff 1 (mixedFG (pointAlphabet c s t) L.μ.period.toNat
    (listOf (landingRows L) (landingRows L).card)
    (listOf (landingColsMix L s t) (landingRows L).card) σ L.δ (outsidePosG L.μ.E L.μ.width g))

/-- **The mixed first response at a denominator coordinate commutes with evaluation.** -/
theorem landingF₁_mixed_eval (hc : L.μ.case = .d) (s t : ℕ) (σ : Fin (landingRows L).card)
    (g : OutsideG L.μ.E L.μ.width) {K : Type*} [Field K]
    (ev : MvPolynomial (LandingCoords L) ℚ →+* K)
    (hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0)
    (hD : (Matrix.of fun i j => pointAlphabet (fun i => ev (MvPolynomial.X i)) s t
      (listOf (landingRows L) (landingRows L).card i -
        listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0)
    (p q : MvPolynomial (LandingCoords L) ℚ)
    (hpq : landingF₁ L s t σ (.inr g) =
      algebraMap _ (CoordField (LandingCoords L)) p /
        algebraMap _ (CoordField (LandingCoords L)) q) (hq : q ≠ 0) :
    mixedPointValue (fun i => ev (MvPolynomial.X i)) s t σ g * ev q = ev p := by
  classical
  set c : LandingCoords L → K := fun i => ev (MvPolynomial.X i) with hcdef
  set GX : (CoordPoly L)[X] := chartBaseG L (fun i => MvPolynomial.X i) s t
  set PX : (CoordPoly L)[X] := chartBaseP L (fun i => MvPolynomial.X i) s
  set u : CoordPoly L := GX.coeff 0
  have hevu : ev u = (chartBaseG L c s t).coeff 0 := by
    simp only [u, GX]
    rw [← Polynomial.coeff_map, map_chartBaseG]; rfl
  set S : Submonoid (CoordPoly L) := (IsUnit.submonoid K).comap ev
  have hS : ∀ x : CoordPoly L, x ∈ S ↔ ev x ≠ 0 := fun x => by
    simp [S, IsUnit.mem_submonoid_iff, isUnit_iff_ne_zero]
  have huS : u ∈ S := (hS u).2 (by rw [hevu]; exact hG)
  have hS0 : S ≤ nonZeroDivisors (CoordPoly L) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero (fun h => (hS x).1 hx (by rw [h, map_zero]))
  set R := Localization S
  have hiP : Function.Injective (algebraMap (CoordPoly L) (CoordField (LandingCoords L))) :=
    IsFractionRing.injective (CoordPoly L) _
  have hunitK : ∀ y : S, IsUnit (algebraMap (CoordPoly L) (CoordField (LandingCoords L)) y) := fun y =>
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hiP).mpr
      (fun h => (hS y).1 y.2 (by rw [h, map_zero])))
  have hunitΛ : ∀ y : S, IsUnit (ev y) := fun y => isUnit_iff_ne_zero.mpr ((hS y).1 y.2)
  set f : R →+* CoordField (LandingCoords L) := IsLocalization.lift (M := S) hunitK
  set φ : R →+* K := IsLocalization.lift (M := S) hunitΛ
  have hf : Function.Injective f := by
    change Function.Injective (IsLocalization.lift _)
    rw [IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun h => congrArg _ ((IsLocalization.injective R hS0) h),
      fun h => congrArg _ (hiP h)⟩
  have hfP : ∀ a : CoordPoly L, f (algebraMap (CoordPoly L) R a) = algebraMap (CoordPoly L) _ a := IsLocalization.lift_eq _
  have hφP : ∀ a : CoordPoly L, φ (algebraMap (CoordPoly L) R a) = ev a := IsLocalization.lift_eq _
  have hunR : ∀ y : S, IsUnit (algebraMap (CoordPoly L) R y) := IsLocalization.map_units R
  set U : Rˣ := (hunR ⟨u, huS⟩).unit
  have hGR : (GX.map (algebraMap (CoordPoly L) R)).coeff 0 = (U : R) := by
    rw [Polynomial.coeff_map]; rfl
  set hR : ℤ → R := polyLetter (PX.map (algebraMap (CoordPoly L) R)) (GX.map (algebraMap (CoordPoly L) R)) U
  have e1 : f.comp (algebraMap (CoordPoly L) R) = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) :=
    RingHom.ext hfP
  have e2 : φ.comp (algebraMap (CoordPoly L) R) = ev := RingHom.ext hφP
  have hfR : (fun n => f (hR n)) = landingBaseAlphabet L s t := by
    funext n
    rw [map_polyLetter f _ _ U hGR, Polynomial.map_map, Polynomial.map_map, e1,
      map_chartBaseP, map_chartBaseG]
    rfl
  have hφR : (fun n => φ (hR n)) = pointAlphabet c s t := by
    funext n
    rw [map_polyLetter φ _ _ U hGR, Polynomial.map_map, Polynomial.map_map, e2,
      map_chartBaseP, map_chartBaseG]
    rfl
  -- the constant block is invertible in `R`
  set B₀ := listOf (landingRows L) (landingRows L).card
  set C₀ := listOf (landingColsMix L s t) (landingRows L).card
  have hdetφ : φ ((Matrix.of fun i j => hR (B₀ i - C₀ j))).det ≠ 0 := by
    rw [RingHom.map_det]
    have : (φ.mapMatrix ((Matrix.of fun i j => hR (B₀ i - C₀ j)))) = fixedConst (pointAlphabet c s t) B₀ C₀ := by
      ext i j; simp [fixedConst, ← hφR]
    rw [this]; exact hD
  have hunDet : IsUnit ((Matrix.of fun i j => hR (B₀ i - C₀ j))).det := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj S ((Matrix.of fun i j => hR (B₀ i - C₀ j))).det
    have h1 : φ ((Matrix.of fun i j => hR (B₀ i - C₀ j))).det * ev b = ev a := by
      have := congrArg φ hab
      simpa [map_mul, hφP] using this
    have ha : ev a ≠ 0 := by rw [← h1]; exact mul_ne_zero hdetφ ((hS b).1 b.2)
    have hbU := hunR b
    have haU : IsUnit (algebraMap (CoordPoly L) R a) := hunR ⟨a, (hS a).2 ha⟩
    refine (IsUnit.mul_right_iff hbU).1 ?_
    convert haU using 1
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
  have hφa : φ a = mixedPointValue c s t σ g := by
    have hm := Gen.map_mixedKindFc φ false hR L.μ.period.toNat B₀ C₀ hDR σ L.δ
      (outsidePosG L.μ.E L.μ.width g)
    have hm' : mixedFG (fun m => φ (hR m)) L.μ.period.toNat B₀ C₀ σ L.δ
        (outsidePosG L.μ.E L.μ.width g) =
        PowerSeries.map φ (Gen.mixedFGc hR L.μ.period.toNat B₀ C₀ σ L.δ
          (outsidePosG L.μ.E L.μ.width g)) := by
      simp only [Gen.mixedKindFc, Bool.false_eq_true, ite_false] at hm
      exact hm
    unfold mixedPointValue
    rw [← hφR, hm']
    simp [ha]
  have hqne : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q ≠ 0 :=
    (map_ne_zero_iff _ hiP).mpr hq
  have key : f (a * algebraMap (CoordPoly L) R q) = f (algebraMap (CoordPoly L) R p) := by
    rw [map_mul, hfa, hfP, hfP, hpq, div_mul_cancel₀ _ hqne]
  have key' := hf key
  have := congrArg φ key'
  rw [map_mul, hφP, hφP, hφa] at this
  exact this

/-- Ring maps out of the coordinate polynomials that agree on the variables of `p` agree on `p`. -/
theorem ringHom_apply_eq_of_agree {K : Type*} [Field K] (ev ev' : CoordPoly L →+* K)
    (p : CoordPoly L) (h : ∀ j ∈ p.vars, ev (MvPolynomial.X j) = ev' (MvPolynomial.X j)) :
    ev p = ev' p := by
  have e : ∀ f : CoordPoly L →+* K,
      f = MvPolynomial.eval₂Hom (f.comp MvPolynomial.C) (fun i => f (MvPolynomial.X i)) :=
    fun f => MvPolynomial.ringHom_ext (fun r => by rw [MvPolynomial.eval₂Hom_C]; rfl) (fun i => by simp)
  have hC : ev.comp MvPolynomial.C = ev'.comp MvPolynomial.C := RingHom.ext_rat _ _
  rw [e ev, e ev']
  exact MvPolynomial.eval₂Hom_congr' hC (fun i hi _ => h i hi) rfl

/-- **The mixed response at a denominator coordinate depends only on the non-outside
coordinates of a field-valued point.**  For an outside-constant entry there are polynomials
`p, q` in the non-outside coordinates, `q ≠ 0`, with `value · q(c) = p(c)` at every point with
nonvanishing `G'(0)` and fixed-block determinant. -/
theorem mixedPointValue_outside_free (hc : L.μ.case = .d) (s t : ℕ)
    (σ : Fin (landingRows L).card) (g : OutsideG L.μ.E L.μ.width)
    (h : OutsideConstant L s t σ (.inr g)) :
    ∃ p q : CoordPoly L, q ≠ 0 ∧
      (∀ j ∈ outsideCoordSet L, j ∉ p.vars ∧ j ∉ q.vars) ∧
      ∀ {K : Type*} [Field K] (ev : CoordPoly L →+* K),
        (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0 →
        (Matrix.of fun i j => pointAlphabet (fun i => ev (MvPolynomial.X i)) s t
          (listOf (landingRows L) (landingRows L).card i -
            listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0 →
        mixedPointValue (fun i => ev (MvPolynomial.X i)) s t σ g * ev q = ev p := by
  obtain ⟨p, q, hq, hpq, hv⟩ := exists_reduced_of_partialField_eq_zero (outsideCoordSet L)
    (a := landingF₁ L s t σ (.inr g)) (by
      rintro k ⟨j, rfl⟩
      have := h j
      rcases j with p | g <;> simpa [outsideDer] using this)
  exact ⟨p, q, hq, hv, fun ev hG hD => landingF₁_mixed_eval hc s t σ g ev hG hD p q hpq hq⟩

/-- **Two points agreeing off the outside coordinates give equal values**, provided the common
denominator `q` does not vanish at them. -/
theorem mixedPointValue_eq_of_agree (hc : L.μ.case = .d) (s t : ℕ)
    (σ : Fin (landingRows L).card) (g : OutsideG L.μ.E L.μ.width)
    (h : OutsideConstant L s t σ (.inr g)) :
    ∃ q : CoordPoly L, q ≠ 0 ∧
      ∀ {K : Type*} [Field K] (ev ev' : CoordPoly L →+* K),
        (∀ j, j ∉ outsideCoordSet L → ev (MvPolynomial.X j) = ev' (MvPolynomial.X j)) →
        ev q ≠ 0 →
        (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0 →
        (chartBaseG L (fun i => ev' (MvPolynomial.X i)) s t).coeff 0 ≠ 0 →
        (Matrix.of fun i j => pointAlphabet (fun i => ev (MvPolynomial.X i)) s t
          (listOf (landingRows L) (landingRows L).card i -
            listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0 →
        (Matrix.of fun i j => pointAlphabet (fun i => ev' (MvPolynomial.X i)) s t
          (listOf (landingRows L) (landingRows L).card i -
            listOf (landingColsMix L s t) (landingRows L).card j)).det ≠ 0 →
        mixedPointValue (fun i => ev (MvPolynomial.X i)) s t σ g =
          mixedPointValue (fun i => ev' (MvPolynomial.X i)) s t σ g := by
  obtain ⟨p, q, hq, hv, hval⟩ := mixedPointValue_outside_free hc s t σ g h
  refine ⟨q, hq, fun {K} _ ev ev' hag hqev hG hG' hD hD' => ?_⟩
  have hp : ev p = ev' p := ringHom_apply_eq_of_agree ev ev' p fun j hj =>
    hag j (fun hjo => (hv j hjo).1 hj)
  have hq' : ev q = ev' q := ringHom_apply_eq_of_agree ev ev' q fun j hj =>
    hag j (fun hjo => (hv j hjo).2 hj)
  have h1 := hval ev hG hD
  have h2 := hval ev' hG' hD'
  rw [← hq', ← hp] at h2
  exact mul_right_cancel₀ hqev (h1.trans h2.symm)

end SkewRibbonRecognition
