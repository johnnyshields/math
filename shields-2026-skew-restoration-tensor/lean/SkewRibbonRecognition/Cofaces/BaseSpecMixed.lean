-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/BaseSpecMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/BaseSpecMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/BaseSpecMixed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BaseSpec
import SkewRibbonRecognition.Cofaces.MixedBasePoint

/-!
# Specializing the wave-free alphabet of the mixed chart to the letters of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:zero-matrix`): the mixed analogue of
`base_spec`.  The letters of the wave-free alphabet lie in the coordinate ring with the constant
coefficient of `G'` inverted, and that ring maps into the fraction field of `Λ` at the point of
`lambda_point_mixed_base`, where the letters up to `N_J` are the `h_n`.

* `base_spec_mixed`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

section Spec

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

/-- **The wave-free alphabet of a mixed landing specializes to `Λ`.**  There are a ring `R`,
an injection `f` of `R` into the coordinate field and a ring map `φ` of `R` to `Frac Λ`, and
letters `hR n` in `R` with `f (hR n)` the wave-free letter and `φ (hR n) = h_n` for `n ≤ N_J`. -/
theorem base_spec_mixed :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* CoordField (LandingCoords L))
      (φ : R →+* FractionRing Lambda) (hR : ℤ → R), Function.Injective f ∧
      (∀ n, f (hR n) = landingBaseAlphabet L s.toNat t.toNat n) ∧
      ∀ n : ℤ, n ≤ span L.μ.E → φ (hR n) = hΛ n := by
  classical
  obtain ⟨c, hc0, hcpt⟩ := lambda_point_mixed_base hΛ (fun m hm => hΛ_of_neg hm)
    (fun {k} {ξ ζ} hξ hζ hle => by
      rw [jtK_hΛ_eq_jtF]; exact det_jtF_ne_zero hξ hζ hle) hc hph
  set P := MvPolynomial (LandingCoords L) ℚ
  set GX : P[X] := chartBaseG L (fun i => MvPolynomial.X i) s.toNat t.toNat
  set PX : P[X] := chartBaseP L (fun i => MvPolynomial.X i) s.toNat
  set u : P := GX.coeff 0
  set ev : P →+* FractionRing Lambda := (MvPolynomial.aeval c).toRingHom
  have hevX : (ev ∘ fun i => (MvPolynomial.X i : P)) = c := by
    funext i; simp only [ev, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X c i
  have hevu : ev u = (chartBaseG L c s.toNat t.toNat).coeff 0 := by
    simp only [u, GX]
    rw [← Polynomial.coeff_map, map_chartBaseG, hevX]
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← hevu, h, map_zero])
  set R := Localization.Away u
  have hinjP : Function.Injective (algebraMap P R) :=
    IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors hu0)
  have hiP : Function.Injective (algebraMap P (CoordField (LandingCoords L))) :=
    IsFractionRing.injective P _
  have huK : IsUnit (algebraMap P (CoordField (LandingCoords L)) u) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hiP).mpr hu0)
  have huΛ : IsUnit (ev u) := isUnit_iff_ne_zero.mpr (by rw [hevu]; exact hc0)
  set f : R →+* CoordField (LandingCoords L) := IsLocalization.Away.lift u huK
  set φ : R →+* FractionRing Lambda := IsLocalization.Away.lift u huΛ
  have hf : Function.Injective f := by
    change Function.Injective (IsLocalization.lift _)
    rw [IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun h => congrArg _ (hinjP h), fun h => congrArg _ (hiP h)⟩
  have hfP : ∀ a : P, f (algebraMap P R a) = algebraMap P _ a := IsLocalization.Away.lift_eq u huK
  have hφP : ∀ a : P, φ (algebraMap P R a) = ev a := IsLocalization.Away.lift_eq u huΛ
  set U : Rˣ := (IsLocalization.Away.algebraMap_isUnit (S := R) u).unit
  have hGR : (GX.map (algebraMap P R)).coeff 0 = (U : R) := by
    rw [Polynomial.coeff_map]; rfl
  set hR : ℤ → R := polyLetter (PX.map (algebraMap P R)) (GX.map (algebraMap P R)) U
  have hfR : (fun n => f (hR n)) = landingBaseAlphabet L s.toNat t.toNat := by
    funext n
    rw [map_polyLetter f _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
    have e1 : f.comp (algebraMap P R) = algebraMap P (CoordField (LandingCoords L)) :=
      RingHom.ext hfP
    rw [e1, map_chartBaseP, map_chartBaseG]
    rfl
  refine ⟨R, inferInstance, f, φ, hR, hf, fun n => congrFun hfR n, fun n hn => ?_⟩
  rw [map_polyLetter φ _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
  have e1 : φ.comp (algebraMap P R) = ev := RingHom.ext hφP
  rw [e1, map_chartBaseP, map_chartBaseG, hevX]
  split_ifs with h
  · rw [hΛ_of_neg h]
  · rw [hcpt n.toNat (by omega), Int.toNat_of_nonneg (by omega)]

end Spec

end SkewRibbonRecognition
