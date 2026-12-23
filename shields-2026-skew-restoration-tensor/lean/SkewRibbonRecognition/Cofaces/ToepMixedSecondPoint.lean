-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedSecondPoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedSecondPoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedSecondPoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedChartAmp
import SkewRibbonRecognition.Cofaces.MixedF1Eval
import SkewRibbonRecognition.Comparison.LandingMixed4Gen

/-!
# The mixed second response at a field-valued point

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: the second response
of the mixed landing at a denominator input of the private range, evaluated at the landing point of
a horizon-two amplified point.  With rational `GG` row `a_j` of the first matrix and the
`ϑ`-remainder `b₂ = F₂ - ∂_{clock} F₁ · R₁ = P / Q`, the second response at the point is
`ev P / ev Q + ∑_j a_j c_{wave j}`.

* `mixed_second_response_point`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison

attribute [local instance] Classical.propDecidable

variable {L : LandingData} {s t : ℕ}

theorem mixed_second_response_point (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hM2 : 2 ≤ L.M)
    (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) (o : OutIn L)
    (hi : (L.μ.width : ℤ) < (inPos L o : ℤ) - L.δ) (a : OutIn L → ℚ)
    (hA : ∀ j, fineMap L (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o)) =
          (a j : CoordField (LandingCoords L)))
    (p₂ q₂ : CoordPoly L) (hq₂ : q₂ ≠ 0)
    (hrem : fineMap L (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 2 o) -
      fineMap L (partialField (clockG L s)
        (fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
          (listOf (landingColsMix L s t) (landingRows L).card) σ 1 o)) *
        PowerSeries.coeff 1 (returnedTail L) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) p₂ /
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q₂)
    {K : Type*} [Field K] (c0 : AmpCoords L.μ 2 → K) (ev : CoordPoly L →+* K)
    (hev : ∀ i, ev (MvPolynomial.X i) = ampEmbed L hM2 c0 i)
    (hG0 : (ampGcm L.μ 2 c0 s t).coeff 0 ≠ 0)
    (hD : (Matrix.of fun b c => pointAlphabetW L (ampEmbed L hM2 c0) s t
      (listOf (landingRows L) (landingRows L).card b -
        listOf (landingColsMix L s t) (landingRows L).card c)).det ≠ 0)
    (hevq : ev q₂ ≠ 0) :
    coeffZ 2 (mixedKindF (inKind L o) (pointAlphabetW L (ampEmbed L hM2 c0) s t)
        L.μ.period.toNat (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ L.δ (inPos L o)) =
      ev p₂ / ev q₂ + ∑ j, (a j : K) *
        ampEmbed L hM2 c0 (.inr (.inl (⟨L.M - 1, by omega⟩, j))) := by
  classical
  set cZ := ampEmbed L hM2 c0 with hcZ
  have hevX : (fun i => ev (MvPolynomial.X i)) = cZ := funext hev
  have hG : (chartG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0 := by
    rw [hevX, hcZ, chartG_ampEmbed_mixed hc hM2]; exact hG0
  obtain ⟨R, _, f, φ, ι, hR, hinj, hfι, hφι, hfα, hφα, hunit, -⟩ :=
    chart_localization_waves (L := L) s t ev hG
  rw [hevX] at hφα
  set B₀ := listOf (landingRows L) (landingRows L).card with hB₀
  set C₀ := listOf (landingColsMix L s t) (landingRows L).card with hC₀
  have hdetφ : φ ((Matrix.of fun i j => hR (B₀ i - C₀ j))).det ≠ 0 := by
    rw [RingHom.map_det]
    have : (φ.mapMatrix ((Matrix.of fun i j => hR (B₀ i - C₀ j)))) =
        Matrix.of fun b c => pointAlphabetW L cZ s t (B₀ b - C₀ c) := by
      ext i j; simp [hφα]
    rw [this]; exact hD
  have hunDet : IsUnit ((Matrix.of fun i j => hR (B₀ i - C₀ j))).det := hunit _ hdetφ
  have hDR : IsUnit (fixedBlock hR L.μ.period.toNat B₀ C₀).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff,
      show PowerSeries.constantCoeff (fixedBlock hR L.μ.period.toNat B₀ C₀).det =
        ((fixedBlock hR L.μ.period.toNat B₀ C₀).map (PowerSeries.constantCoeff (R := R))).det from
        RingHom.map_det (PowerSeries.constantCoeff (R := R)) _,
      show (fixedBlock hR L.μ.period.toNat B₀ C₀).map (PowerSeries.constantCoeff (R := R)) =
        Matrix.of fun i j => hR (B₀ i - C₀ j) from Matrix.ext fun b c' => by
          simp [fixedBlock, respSeries]]
    exact hunDet
  set X0 := coeffZ 2 (Gen.mixedKindFc (inKind L o) hR L.μ.period.toNat B₀ C₀ σ L.δ (inPos L o))
    with hX0
  have hfα' : (fun m => f (hR m)) = landingAlphabet L s t := funext hfα
  have hφα' : (fun m => φ (hR m)) = pointAlphabetW L cZ s t := funext hφα
  have hfX : f X0 = coeffZ 2 (mixedKindF (inKind L o) (landingAlphabet L s t) L.μ.period.toNat B₀ C₀
      σ L.δ (inPos L o)) := by
    have hm := Gen.map_mixedKindFc f (inKind L o) hR L.μ.period.toNat B₀ C₀ hDR σ L.δ (inPos L o)
    rw [hX0, ← coeffZ_map f, ← hm, hfα', Gen.mixedKindFc_eq]
  have hφX : φ X0 = coeffZ 2 (mixedKindF (inKind L o) (pointAlphabetW L cZ s t) L.μ.period.toNat B₀
      C₀ σ L.δ (inPos L o)) := by
    have hm := Gen.map_mixedKindFc φ (inKind L o) hR L.μ.period.toNat B₀ C₀ hDR σ L.δ (inPos L o)
    rw [hX0, ← coeffZ_map φ, ← hm, hφα', Gen.mixedKindFc_eq]
  rw [← hφX]
  have hland := mixed_second_response_at_landing hc hph σ hσ o hi
  rw [← hfX] at hland
  have hwave : ∀ j, PowerSeries.coeff 1 (waveTail L j) =
      landingX L (.inr (.inl (⟨L.M - 1, by omega⟩, j))) := fun j => coeff_one_waveTail hM2 j
  simp only [← hB₀, ← hC₀] at hland
  simp only [hA, hwave] at hland
  have hiP : Function.Injective (algebraMap (CoordPoly L) (CoordField (LandingCoords L))) :=
    IsFractionRing.injective (CoordPoly L) _
  have hqne : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) q₂ ≠ 0 :=
    (map_ne_zero_iff _ hiP).mpr hq₂
  set Yw : OutIn L → R := fun j => ι (algebraMap ℚ (CoordPoly L) (a j)) *
    ι (MvPolynomial.X (.inr (.inl (⟨L.M - 1, by omega⟩, j)))) with hYw
  have hfY : ∀ j, f (Yw j) = (a j : CoordField (LandingCoords L)) *
      landingX L (.inr (.inl (⟨L.M - 1, by omega⟩, j))) := by
    intro j
    have h1 : ∀ x, f (ι x) = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) x :=
      fun x => RingHom.congr_fun hfι x
    rw [hYw, map_mul, h1, h1]
    have : algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (algebraMap ℚ (CoordPoly L) (a j)) = (a j : CoordField (LandingCoords L)) :=
      eq_ratCast ((algebraMap (CoordPoly L) (CoordField (LandingCoords L))).comp
        (algebraMap ℚ (CoordPoly L))) (a j)
    rw [this]; rfl
  have hφY : ∀ j, φ (Yw j) = (a j : K) *
      cZ (.inr (.inl (⟨L.M - 1, by omega⟩, j))) := by
    intro j
    have h1 : ∀ x, φ (ι x) = ev x := fun x => RingHom.congr_fun hφι x
    rw [hYw, map_mul, h1, h1]
    have : ev (algebraMap ℚ (CoordPoly L) (a j)) = (a j : K) :=
      eq_ratCast (ev.comp (algebraMap ℚ (CoordPoly L))) (a j)
    rw [this, hev]
  have hfeq : f ((X0 - ∑ j, Yw j) * ι q₂) = f (ι p₂) := by
    have h1 : ∀ x, f (ι x) = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) x :=
      fun x => RingHom.congr_fun hfι x
    rw [map_mul, map_sub, map_sum, hland, h1, h1]
    simp only [hfY]
    rw [← sub_eq_zero]
    have : ∀ x y z : CoordField (LandingCoords L), x + y - z = x + (y - z) := fun _ _ _ => by ring
    have e := hrem
    field_simp at e ⊢
    linear_combination e
  have key := hinj hfeq
  have key' := congrArg φ key
  have h1 : ∀ x, φ (ι x) = ev x := fun x => RingHom.congr_fun hφι x
  rw [map_mul, map_sub, map_sum, h1, h1] at key'
  simp only [hφY] at key'
  have h2 : φ X0 - ∑ j, (a j : K) * cZ (.inr (.inl (⟨L.M - 1, by omega⟩, j))) =
      ev p₂ / ev q₂ := by
    rw [eq_div_iff hevq]; exact key'
  linear_combination h2

end SkewRibbonRecognition
