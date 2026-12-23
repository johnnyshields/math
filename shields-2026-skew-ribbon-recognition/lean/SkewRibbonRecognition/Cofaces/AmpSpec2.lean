/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.AmpLambdaPoint2
import SkewRibbonRecognition.Cofaces.BaseSpec

/-!
# Specializing the amplified chart to the letters of `Λ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy` ("The dense full
chart ... the `D₂` solve recovers every source coefficient"): the letters of the dense chart of
`Z = Row₂ ∘_μ J` lie in the coordinate ring with the constant coefficient of `G_full` inverted, and
that ring maps into the fraction field of `Λ` at the point of `lambda_point_amp2`, where the letters
through degree `2r + v` are the `h_n`.

* `map_ampPc`, `map_ampGc`: the chart commutes with ring maps.
* `amp_spec`: the ring `R`, the injection `f` into the coordinate field and the specialization `φ`
  to `Frac Λ`, with `f (hR n)` the amplified letter and `φ (hR n) = h_n` for `n ≤ 2r + v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

theorem map_ampPc {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (μ : MarkedInner)
    (M : ℕ) (c : AmpCoords μ M → A) (s : ℕ) :
    (ampPc μ M c s).map g = ampPc μ M (g ∘ c) s := by
  unfold ampPc returnedShift
  simp [Polynomial.map_sum, Polynomial.map_add, apply_ite]

theorem map_ampGc {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B) (μ : MarkedInner)
    (M : ℕ) (c : AmpCoords μ M → A) (s t : ℕ) :
    (ampGc μ M c s t).map g = ampGc μ M (g ∘ c) s t := by
  unfold ampGc
  simp [Polynomial.map_sum, Polynomial.map_add, apply_ite]

section Spec

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) (hW : μ.W.Nonempty) {s t : ℤ}
  (hph : μ.IsPhases s t)
include hl hc hW hph

theorem amp_spec :
    ∃ (R : Type) (_ : CommRing R) (f : R →+* CoordField (AmpCoords μ 2))
      (φ : R →+* FractionRing Lambda) (hR : ℤ → R), Function.Injective f ∧
      (∀ n, f (hR n) = ampAlphabet μ 2 s.toNat t.toNat n) ∧
      ∀ n : ℤ, n ≤ 2 * μ.period + μ.width → φ (hR n) = hΛ n := by
  classical
  obtain ⟨c, hc0, hcpt⟩ := lambda_point_amp2 hΛ (fun m hm => hΛ_of_neg hm)
    (fun {k} {ξ ζ} hξ hζ hle => by
      rw [jtK_hΛ_eq_jtF]; exact det_jtF_ne_zero hξ hζ hle) hl hc hW hph
  set P := MvPolynomial (AmpCoords μ 2) ℚ
  set GX : P[X] := ampGc μ 2 (fun i => MvPolynomial.X i) s.toNat t.toNat
  set PX : P[X] := ampPc μ 2 (fun i => MvPolynomial.X i) s.toNat
  set u : P := GX.coeff 0
  set ev : P →+* FractionRing Lambda := (MvPolynomial.aeval c).toRingHom
  have hevX : (ev ∘ fun i => (MvPolynomial.X i : P)) = c := by
    funext i; simp only [ev, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact MvPolynomial.aeval_X c i
  have hevu : ev u = (ampGc μ 2 c s.toNat t.toNat).coeff 0 := by
    simp only [u, GX]
    rw [← Polynomial.coeff_map, map_ampGc, hevX]
  have hu0 : u ≠ 0 := fun h => hc0 (by rw [← hevu, h, map_zero])
  set R := Localization.Away u
  have hinjP : Function.Injective (algebraMap P R) :=
    IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors hu0)
  have hiP : Function.Injective (algebraMap P (CoordField (AmpCoords μ 2))) :=
    IsFractionRing.injective P _
  have huK : IsUnit (algebraMap P (CoordField (AmpCoords μ 2)) u) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ hiP).mpr hu0)
  have huΛ : IsUnit (ev u) := isUnit_iff_ne_zero.mpr (by rw [hevu]; exact hc0)
  set f : R →+* CoordField (AmpCoords μ 2) := IsLocalization.Away.lift u huK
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
  have hfR : (fun n => f (hR n)) = ampAlphabet μ 2 s.toNat t.toNat := by
    funext n
    rw [map_polyLetter f _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
    have e1 : f.comp (algebraMap P R) = algebraMap P (CoordField (AmpCoords μ 2)) :=
      RingHom.ext hfP
    rw [e1]
    have e2 : (algebraMap P (CoordField (AmpCoords μ 2))) ∘ (fun i => MvPolynomial.X i) =
        ampX μ 2 := rfl
    have hP' : PX.map (algebraMap P (CoordField (AmpCoords μ 2))) = ampP μ 2 s.toNat := by
      simp only [PX]; rw [map_ampPc, e2]; rfl
    have hG' : GX.map (algebraMap P (CoordField (AmpCoords μ 2))) = ampG μ 2 t.toNat := by
      simp only [GX]; rw [map_ampGc, e2]; rfl
    rw [hP', hG']
    rfl
  refine ⟨R, inferInstance, f, φ, hR, hf, fun n => congrFun hfR n, fun n hn => ?_⟩
  rw [map_polyLetter φ _ _ U hGR, Polynomial.map_map, Polynomial.map_map]
  have e1 : φ.comp (algebraMap P R) = ev := RingHom.ext hφP
  rw [e1, map_ampPc, map_ampGc, hevX]
  split_ifs with h
  · rw [hΛ_of_neg h]
  · rw [hcpt n.toNat (by omega), Int.toNat_of_nonneg (by omega)]

end Spec

end SkewRibbonRecognition
