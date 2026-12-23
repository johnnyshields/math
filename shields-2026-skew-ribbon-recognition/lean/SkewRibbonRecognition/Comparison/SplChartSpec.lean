/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.ChartLettersOrd
import SkewRibbonRecognition.Cofaces.LambdaPointOrdSpec

/-!
# The chart specialization, with the point's coordinates exposed

`ordinary_chart_specialization` with the coordinate values of the point: each chart coordinate
`landingX i` is `f (γ i)` and `φ (γ i) = c i`, and `c` at a low denominator coordinate is the
fixed-word solution `g` (`lambda_point_ord_spec`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

section Spec

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **The specialization of the ordinary chart's letters.** -/
theorem ordinary_chart_specialization_coord :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* CoordField (LandingCoords L))
      (φ : R →+* FractionRing Lambda) (hR : ℤ → R) (γ : LandingCoords L → R)
      (g : ℤ → FractionRing Lambda) (c : LandingCoords L → FractionRing Lambda),
      Function.Injective f ∧ (fun n => f (hR n)) = landingAlphabet L s.toNat t.toNat ∧
        (∀ n : ℤ, n < 2 * L.μ.period → φ (hR n) = algebraMap Lambda (FractionRing Lambda) (hh n)) ∧
        (∀ i, f (γ i) = landingX L i) ∧ (∀ i, φ (γ i) = c i) ∧
        (∀ y, y ∉ fixedColsA L.μ t → g y = 0) ∧
        (∀ x ∈ fixedRowsA L.μ s, hΛK (x - t) + ∑ y ∈ fixedColsA L.μ t, g y * hΛK (x - y) = 0) ∧
        (∀ k : ℕ, c (.inr (.inr (.inl (.inr k)))) = g k) := by
  classical
  obtain ⟨g, c, hg0, hgrow, hc0, hcpt, hcg, -⟩ := lambda_point_ord_spec hΛK (fun m hm => hΛK_neg hm) hΛK_detK hc hW hph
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
  refine ⟨R, inferInstance, f, φ, hR, fun i => algebraMap P R (MvPolynomial.X i), g, c, hf, hfR, ?_, ?_, ?_, hg0, hgrow, hcg⟩
  · intro n hn
    rw [map_polyLetter φ _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
    have e1 : φ.comp (algebraMap P R) = ev := RingHom.ext hφP
    rw [e1, map_chartP, map_chartG, hevX]
    split_ifs with h
    · rw [hh_of_neg h, map_zero]
    · rw [hcpt n.toNat (by omega), Int.toNat_of_nonneg (by omega)]
      rfl
  · intro i
    rw [hfP]
    rfl
  · intro i
    rw [hφP]
    exact congrFun hevX i

end Spec

end SkewRibbonRecognition
