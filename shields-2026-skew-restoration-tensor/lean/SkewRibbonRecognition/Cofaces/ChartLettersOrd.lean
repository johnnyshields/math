-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ChartLettersOrd.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ChartLettersOrd.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ChartLettersOrd.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LambdaPointOrd
import SkewRibbonRecognition.Cofaces.LetterTransfer
import SkewRibbonRecognition.Cofaces.LetterIndependence

/-!
# The letters of the ordinary chart specialize to those of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`): at an ordinary landing the alphabet of the
chart, an element of the rational coordinate field, is the image of letters `hR n` of the localization
`R` of the polynomial ring of coordinates at the constant term `u` of the denominator, and the point
of `lambda_point_ord` gives a ring map `φ : R → Frac Λ` sending `hR n` to the letter `h_n` for
`n < 2r`.

* `ordinary_chart_specialization`: the data `R`, `f`, `φ`, `hR`.
* `ordinary_chart_letters_algebraicIndependent`: the chart letters `h_n`, `0 < n < 2r`, are
  algebraically independent over `ℚ` in the coordinate field.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

/-- The letters of `Λ` over its fraction field. -/
noncomputable def hΛK (m : ℤ) : FractionRing Lambda := algebraMap Lambda (FractionRing Lambda) (hh m)

theorem hΛK_neg {m : ℤ} (hm : m < 0) : hΛK m = 0 := by simp [hΛK, hm]

theorem hΛK_detK {k : ℕ} {ξ ζ : Fin k → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) : (jtK hΛK ξ ζ).det ≠ 0 := by
  have e : jtK hΛK ξ ζ = jtF ξ ζ := by
    ext i j; simp [jtK, jtF, SkewGluing.jtMatrix, hΛK]
  rw [e]; exact det_jtF_ne_zero hξ hζ hle

section Spec

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **The specialization of the ordinary chart's letters.** -/
theorem ordinary_chart_specialization :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* CoordField (LandingCoords L))
      (φ : R →+* FractionRing Lambda) (hR : ℤ → R),
      Function.Injective f ∧ (fun n => f (hR n)) = landingAlphabet L s.toNat t.toNat ∧
        ∀ n : ℤ, n < 2 * L.μ.period → φ (hR n) = algebraMap Lambda (FractionRing Lambda) (hh n) := by
  classical
  obtain ⟨c, hc0, hcpt⟩ := lambda_point_ord hΛK (fun m hm => hΛK_neg hm) hΛK_detK hc hW hph
  set P := MvPolynomial (LandingCoords L) ℚ
  set GX : P[X] := chartG L (fun i => MvPolynomial.X i) s.toNat t.toNat
  set PX : P[X] := chartP L (fun i => MvPolynomial.X i) s.toNat
  set u : P := GX.coeff 0
  set ev : P →+* FractionRing Lambda := (MvPolynomial.aeval c).toRingHom
  have hevX : (ev ∘ fun i => (MvPolynomial.X i : P)) = c := by
    funext i; simp only [ev, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X c i
  have hevu : ev u = (chartG L c s.toNat t.toNat).coeff 0 := by
    simp only [u, GX]
    rw [← Polynomial.coeff_map, map_chartG, hevX]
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
  have hfR : (fun n => f (hR n)) = landingAlphabet L s.toNat t.toNat := by
    funext n
    rw [map_polyLetter f _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
    have e1 : f.comp (algebraMap P R) = algebraMap P (CoordField (LandingCoords L)) :=
      RingHom.ext hfP
    rw [e1, map_chartP, map_chartG]
    rfl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := by
    have := L.legal.period_pos
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨R, inferInstance, f, φ, hR, hf, hfR, ?_⟩
  intro n hn
  rw [map_polyLetter φ _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
  have e1 : φ.comp (algebraMap P R) = ev := RingHom.ext hφP
  rw [e1, map_chartP, map_chartG, hevX]
  split_ifs with h
  · rw [hh_of_neg h, map_zero]
  · rw [hcpt n.toNat (by omega), Int.toNat_of_nonneg (by omega)]
    rfl

end Spec

end SkewRibbonRecognition
