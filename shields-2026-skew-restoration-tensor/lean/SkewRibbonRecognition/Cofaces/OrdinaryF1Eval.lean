-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1Eval.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1Eval.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1Eval.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedF1Eval

/-!
# Letters of the chart in a localization of the coordinate polynomials

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:ordinary-zero`): the common
framework for evaluating a first-response entry of any landing at a point of a field.

Let `ev : ℚ[coordinates] → K` be a ring map into a field with `G'(0) ≠ 0` at the point.  The
localization `R` of the coordinate polynomials at the elements not killed by `ev` carries letters
`hR : ℤ → R`, and two maps, `f : R → Frac` (injective) and `φ : R → K`, with

* `f (hR n)` the wave-free alphabet `landingBaseAlphabet` of the chart,
* `φ (hR n)` the alphabet `pointAlphabet` at the point,
* `φ x ≠ 0 → IsUnit x`: an element of `R` that does not vanish at the point is a unit;
* every `x : R` is `ι a / ι b` with `ev b ≠ 0`.

Any expression in the letters that is built from determinants and solves of linear systems whose
determinants are nonzero at the point is therefore evaluated compatibly under `f` and `φ`.

* `letter_localization`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {L : LandingData}

/-- **The letters of the chart in a localization.** -/
theorem letter_localization (s t : ℕ) {K : Type*} [Field K]
    (ev : MvPolynomial (LandingCoords L) ℚ →+* K)
    (hG : (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* CoordField (LandingCoords L)) (φ : R →+* K)
      (ι : MvPolynomial (LandingCoords L) ℚ →+* R) (hR : ℤ → R),
      Function.Injective f ∧
      f.comp ι = algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L)) ∧
      φ.comp ι = ev ∧
      (∀ n, f (hR n) = landingBaseAlphabet L s t n) ∧
      (∀ n, φ (hR n) = pointAlphabet (fun i => ev (MvPolynomial.X i)) s t n) ∧
      (∀ x : R, φ x ≠ 0 → IsUnit x) ∧
      (∀ x : R, ∃ a b : MvPolynomial (LandingCoords L) ℚ, ev b ≠ 0 ∧ x * ι b = ι a) := by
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
  have hunitK : ∀ y : S, IsUnit (algebraMap (CoordPoly L) (CoordField (LandingCoords L)) y) :=
    fun y => isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hiP).mpr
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
  have hfP : ∀ a : CoordPoly L, f (algebraMap (CoordPoly L) R a) =
      algebraMap (CoordPoly L) _ a := IsLocalization.lift_eq _
  have hφP : ∀ a : CoordPoly L, φ (algebraMap (CoordPoly L) R a) = ev a :=
    IsLocalization.lift_eq _
  have hunR : ∀ y : S, IsUnit (algebraMap (CoordPoly L) R y) := IsLocalization.map_units R
  set U : Rˣ := (hunR ⟨u, huS⟩).unit
  have hGR : (GX.map (algebraMap (CoordPoly L) R)).coeff 0 = (U : R) := by
    rw [Polynomial.coeff_map]; rfl
  set hR : ℤ → R :=
    polyLetter (PX.map (algebraMap (CoordPoly L) R)) (GX.map (algebraMap (CoordPoly L) R)) U
  have e1 : f.comp (algebraMap (CoordPoly L) R) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) := RingHom.ext hfP
  have e2 : φ.comp (algebraMap (CoordPoly L) R) = ev := RingHom.ext hφP
  refine ⟨R, inferInstance, f, φ, algebraMap (CoordPoly L) R, hR, hf, e1, e2, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [map_polyLetter f _ _ U hGR, Polynomial.map_map, Polynomial.map_map, e1,
      map_chartBaseP, map_chartBaseG]
    rfl
  · intro n
    rw [map_polyLetter φ _ _ U hGR, Polynomial.map_map, Polynomial.map_map, e2,
      map_chartBaseP, map_chartBaseG]
    rfl
  · intro x hx
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj S x
    have h1 : φ x * ev b = ev a := by
      have := congrArg φ hab
      simpa [map_mul, hφP] using this
    have ha : ev a ≠ 0 := by rw [← h1]; exact mul_ne_zero hx ((hS b).1 b.2)
    have hbU := hunR b
    have haU : IsUnit (algebraMap (CoordPoly L) R a) := hunR ⟨a, (hS a).2 ha⟩
    refine (IsUnit.mul_right_iff hbU).1 ?_
    convert haU using 1
  · intro x
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj S x
    exact ⟨a, b, (hS b).1 b.2, hab⟩

end SkewRibbonRecognition
