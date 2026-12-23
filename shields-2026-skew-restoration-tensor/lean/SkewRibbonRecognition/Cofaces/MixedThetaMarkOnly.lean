-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedThetaMarkOnly.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedThetaMarkOnly.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedThetaMarkOnly.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedThetaPulse
import SkewRibbonRecognition.Cofaces.MixedThetaRestricted
import SkewRibbonRecognition.Cofaces.MixedWaveTwoDer
import SkewRibbonRecognition.Cofaces.MixedCutoff

/-!
# The order-zero contact residual is untouched by a private pulse

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("the surviving second
derivative is that of the actual mark-only `T_0`, hence is zero"): a derivation shifting the
alphabet by a private position `i > v` (so that every mark-row index falls below it) annihilates
the order-zero coefficient of `Θ_β = ℓ ℋ_{B₀ - β}`.  The record `ℓ` vanishes at its private rows at
order zero, and every other index entering the variation lies below the pulse.

* `coeff_zero_serDer_mixedTheta_private`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {K : Type*} [CommRing K] [Algebra ℚ K] {k : ℕ}

theorem coeff_zero_serDer_mixedTheta_private (d : Derivation ℚ K K) (h g : ℤ → K) (r : ℕ)
    (i β : ℤ) (v : ℕ) (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (hBC : ∀ b c', B₀ b - C₀ c' - i < r)
    (hβ : ∀ b, B₀ b - β - i < r) (hD : IsUnit (fixedBlock h r B₀ C₀).det)
    (hpriv : ∀ x, (v : ℤ) < B₀ x → coeff 0 (mixedEll h r B₀ C₀ σ x) = 0)
    (hmk1 : ∀ x y, ¬ (v : ℤ) < B₀ x → B₀ x - C₀ y - i < 0)
    (hmk2 : ∀ b, ¬ (v : ℤ) < B₀ b → B₀ b - (β + i) < 0) :
    d (coeff 0 (mixedTheta h r B₀ C₀ σ β)) = 0 := by
  have hd0 : ∀ m, d (h m) = g (m - (((0 : ℕ) : ℤ) * r + i)) := fun m => by simpa using hd m
  have h1 := serDer_mixedTheta_pulse d h g r 0 i β hg hd0 B₀ C₀ σ hBC hβ hD
  rw [← coeff_serDer, h1, pow_zero, one_mul]
  unfold mixedThetaXi
  rw [map_sub]
  have hA : coeff 0 (∑ b, mixedEll h r B₀ C₀ σ b * respSeries g r (B₀ b - (β + i))) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : (v : ℤ) < B₀ b
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hpriv b hb, zero_mul]
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
      have : PowerSeries.constantCoeff (respSeries g r (B₀ b - (β + i))) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, respSeries, coeff_mk]
        simp only [Nat.cast_zero, zero_mul, zero_add]
        exact hg _ (hmk2 b hb)
      rw [this, mul_zero]
  have hB : coeff 0 (∑ x, ∑ y, ∑ b, (fixedBlock h r B₀ C₀)⁻¹ σ x *
      fixedBlock g r B₀ (fun c' => C₀ c' + i) x y * (fixedBlock h r B₀ C₀)⁻¹ y b *
        respSeries h r (B₀ b - β)) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hx : (v : ℤ) < B₀ x
    · have : coeff 0 ((fixedBlock h r B₀ C₀)⁻¹ σ x) = 0 := hpriv x hx
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at this ⊢
      simp only [map_mul, this, zero_mul]
    · have : PowerSeries.constantCoeff (fixedBlock g r B₀ (fun c' => C₀ c' + i) x y) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp only [fixedBlock, Matrix.of_apply, respSeries, coeff_mk, Nat.cast_zero, zero_mul,
          zero_add]
        exact hg _ (by have := hmk1 x y hx; linarith)
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp only [map_mul, this, mul_zero, zero_mul]
  rw [hA, hB, sub_zero]

section Landing

open SkewGluing Endpoints

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgMTMO {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

/-- **The mark-only `T_0` carries no private-coordinate variation**: `∂_g T_0 = 0` for an outside
denominator input `g` with `v < g < r`. -/
theorem partialField_mixedThetaRecord_zero_private (hc : L.μ.case = .d) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : natColsMix L s t σ = s) {r v : ℕ} (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (β : ℕ) (g : OutsideG L.μ.E L.μ.width)
    (hgv : v < g.val.toNat) (hgr : g.val.toNat < r) :
    partialField (landingGC L g)
      (mixedThetaRecord L s t r (natRows L) (natColsMix L s t) σ β 0) = 0 := by
  classical
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have nl := mixedListFacts hc hph
  have hlo : ∀ b, natRows L b ≤ v ↔ natColsMix L s t b ≤ v := fun b => by
    have := nl.hlo b; omega
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv
    (natRows L) (natColsMix L s t) nl.hρ nl.hκ
  obtain ⟨hDu₀, hD₀⟩ := mixed_fixed_units hc hph L.M r v hr hv (natRows L) (natColsMix L s t)
    nl.hBinj nl.hCinj nl.hρ nl.hκ hlo
  have hagree : ∀ n, n < r → coeff n (wholeH L s t) = coeff n (mixedNeutralH L t) := fun n hn =>
    wholeH_agree hc s t n (by omega)
  have hDuw : IsUnit (fixedBlock (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det :=
    fixedBlock_isUnit_congr _ _ _ _ _ hB hagree hDu₀
  have hσC : natColsMix L s t σ ≤ v := by
    obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
    omega
  have hσB : natRows L σ ≤ v := (hlo σ).mpr hσC
  have hn0 : (0 : ℤ) ≤ (g.val.toNat : ℤ) := by positivity
  have hBlt : ∀ b', ((natRows L b' : ℕ) : ℤ) < r := fun b' => by exact_mod_cast hB b'
  have hCpos : ∀ c', (0 : ℤ) ≤ ((natColsMix L s t c' : ℕ) : ℤ) := fun c' => by positivity
  have hBpos : ∀ b', (0 : ℤ) ≤ ((natRows L b' : ℕ) : ℤ) := fun b' => by positivity
  set Gp : F⟦X⟧ := ((landingBaseG L s t : Polynomial F) : F⟦X⟧) with hGp
  set Pp : F⟦X⟧ := ((landingBaseP L s : Polynomial F) : F⟦X⟧) with hPp
  have hP0d : ∀ m, partialField (landingGC L g) (coeff m Pp) = 0 := fun m => by
    rw [hPp, Polynomial.coeff_coe]
    exact der_coeff_landingBaseP s (landingGC L g) (fun k h => by simp [landingGC] at h)
      (fun p h => by simp [landingGC, landingPC] at h) (fun m h => by simp [landingGC] at h) m
  have hG0d : ∀ m, partialField (landingGC L g) (coeff m Gp)
      = if m = g.val.toNat then 1 else 0 := fun m => by
    rw [hGp, Polynomial.coeff_coe]
    exact inDer_landingBaseG_mixed s t hc g m
  have hA := (alph_der_den (partialField (landingGC L g)) Pp Gp (landingBaseGinv s t)
    g.val.toNat (landingBaseGinv_mul s t) hP0d hG0d).1
  have hdet : IsUnit (Matrix.of fun b c => alphabet (wholeH L s t)
      (((natRows L b : ℕ) : ℤ) - (natColsMix L s t c : ℕ))).det := by
    have h1 := (PowerSeries.isUnit_iff_constantCoeff).mp hDuw
    have hmap : (fixedBlock (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
        (fun c => ((natColsMix L s t c : ℕ) : ℤ))).map
        (PowerSeries.constantCoeff : PowerSeries F →+* F) =
        Matrix.of fun b c => alphabet (wholeH L s t)
          (((natRows L b : ℕ) : ℤ) - (natColsMix L s t c : ℕ)) := by
      ext b c; simp [fixedBlock, respSeries]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hmap] at h1
    exact h1
  have hpriv : ∀ x, (v : ℤ) < ((natRows L x : ℕ) : ℤ) →
      coeff 0 (mixedEll (alphabet (wholeH L s t)) r (fun b => ((natRows L b : ℕ) : ℤ))
        (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ x) = 0 := by
    intro x hx
    refine mixedEll_coeff_zero_private_ring (alphabet (wholeH L s t)) r
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))
      (fun b => natRows L b ≤ v) ?_ hdet σ hσB x (by omega)
    intro b' c' hb' hc'
    refine alphabet_neg _ ?_
    have h6 : ¬ natRows L c' ≤ v := hc'
    have h7 : ¬ natColsMix L s t c' ≤ v := fun h => h6 ((hlo c').mpr h)
    have h8 : natRows L b' ≤ v := hb'
    have h9 := (hlo c')
    omega
  have := coeff_zero_serDer_mixedTheta_private (partialField (landingGC L g))
    (alphabet (wholeH L s t)) (alphabet (kindS false Pp (landingBaseGinv s t))) r
    (g.val.toNat : ℤ) (β : ℤ) v (fun m hm => alphabet_neg _ hm) (fun m => hA m)
    (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
    (fun b' c' => by have := hBlt b'; have := hCpos c'; omega)
    (fun b' => by
      have h1 := hBlt b'
      have h2 : (0 : ℤ) ≤ (β : ℤ) := by positivity
      omega) hDuw hpriv
    (fun x y hx => by
      have h1 : ((natRows L x : ℕ) : ℤ) ≤ v := by omega
      have := hCpos y
      omega)
    (fun b hb => by
      have h1 : ((natRows L b : ℕ) : ℤ) ≤ v := by omega
      have h2 : (0 : ℤ) ≤ (β : ℤ) := by positivity
      omega)
  exact this

end Landing

end SkewRibbonRecognition.Comparison
