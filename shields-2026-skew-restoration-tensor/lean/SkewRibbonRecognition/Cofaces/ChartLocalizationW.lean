-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartLocalizationW.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartLocalizationW.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartLocalizationW.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryF1Eval
import SkewRibbonRecognition.Cofaces.ChartSpecialization
import SkewRibbonRecognition.Cofaces.LandingBasePoint

/-!
# The letters of the landing chart with its waves, in a localization

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the analogue of
`letter_localization` for the full chart `(chartP, chartG)` of a landing, waves included, at a point
of a field.  Valid for ordinary, empty and mixed landings, since `chartP` and `chartG` carry the
case.

* `pointAlphabetW`: the alphabet `P / G` of the full chart at a point.
* `chart_localization_waves`: the ring `R`, the injection `f` into the coordinate field, the
  specialization `φ` to the point, and the letters `hR`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

variable {L : LandingData}

/-- The alphabet of the full landing chart at a point `c` of a field. -/
noncomputable def pointAlphabetW {K : Type*} [Field K] (L : LandingData) (c : LandingCoords L → K)
    (s t : ℕ) : ℤ → K := fun n =>
  if n < 0 then 0 else
    PowerSeries.coeff n.toNat ((chartP L c s : PowerSeries K) * (chartG L c s t : PowerSeries K)⁻¹)

theorem chart_localization_waves (s t : ℕ) {K : Type*} [Field K]
    (ev : MvPolynomial (LandingCoords L) ℚ →+* K)
    (hG : (chartG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* CoordField (LandingCoords L)) (φ : R →+* K)
      (ι : MvPolynomial (LandingCoords L) ℚ →+* R) (hR : ℤ → R),
      Function.Injective f ∧
      f.comp ι = algebraMap (MvPolynomial (LandingCoords L) ℚ) (CoordField (LandingCoords L)) ∧
      φ.comp ι = ev ∧
      (∀ n, f (hR n) = landingAlphabet L s t n) ∧
      (∀ n, φ (hR n) = pointAlphabetW L (fun i => ev (MvPolynomial.X i)) s t n) ∧
      (∀ x : R, φ x ≠ 0 → IsUnit x) ∧
      (∀ x : R, ∃ a b : MvPolynomial (LandingCoords L) ℚ, ev b ≠ 0 ∧ x * ι b = ι a) := by
  classical
  set c : LandingCoords L → K := fun i => ev (MvPolynomial.X i) with hcdef
  set GX : (CoordPoly L)[X] := chartG L (fun i => MvPolynomial.X i) s t
  set PX : (CoordPoly L)[X] := chartP L (fun i => MvPolynomial.X i) s
  set u : CoordPoly L := GX.coeff 0
  have hevu : ev u = (chartG L c s t).coeff 0 := by
    simp only [u, GX]
    rw [← Polynomial.coeff_map, map_chartG]; rfl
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
      map_chartP, map_chartG]
    rfl
  · intro n
    rw [map_polyLetter φ _ _ U hGR, Polynomial.map_map, Polynomial.map_map, e2,
      map_chartP, map_chartG]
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
