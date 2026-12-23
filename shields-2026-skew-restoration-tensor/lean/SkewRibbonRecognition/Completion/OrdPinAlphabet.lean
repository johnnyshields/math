-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinAlphabet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinAlphabet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinAlphabet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinLift
import SkewRibbonRecognition.Comparison.LandingWaves

/-!
# The neutral alphabet of the antitranspose under `φ`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: `φ` carries the neutral
numerator of `L.anti` to `(-1)^s / R_0` times the reflected denominator of `L`, and the
denominator of `L.anti` to `(-1)^s / R_0` times the reflected neutral numerator, so the alphabet
of `L.anti` is carried to the alphabet of the reflected inverse, `G(-z) / P(-z)`.

* `map_inv_ps`, `phi_neutralP`, `phi_baseG`, `phi_chartAlphabet`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

theorem map_inv_ps {K K' : Type*} [Field K] [Field K'] (f : K →+* K') (u : PowerSeries K) :
    PowerSeries.map f u⁻¹ = (PowerSeries.map f u)⁻¹ := by
  by_cases h : PowerSeries.constantCoeff u = 0
  · have h' : PowerSeries.constantCoeff (PowerSeries.map f u) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, h, map_zero]
    rw [PowerSeries.inv_eq_zero.2 h, PowerSeries.inv_eq_zero.2 h', map_zero]
  · have h' : PowerSeries.constantCoeff (PowerSeries.map f u) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact (map_ne_zero_iff _ f.injective).2 h
    refine (PowerSeries.eq_inv_iff_mul_eq_one h').2 ?_
    rw [← map_mul, PowerSeries.inv_mul_cancel _ h, map_one]

variable {L : LandingData}

/-- Mapping a sum of monomials through `φ` maps the coefficients. -/
theorem map_coordSum {ι : Type*} (f : CoordField ι →+* CoordField (LandingCoords L))
    {α : Type*} (S : Finset α) (c : α → CoordField ι) (n : α → ℕ) :
    (∑ a ∈ S, Polynomial.C (c a) * (Polynomial.X : (CoordField ι)[X]) ^ n a).map f
      = ∑ a ∈ S, Polynomial.C (f (c a)) * (Polynomial.X : (CoordField (LandingCoords L))[X]) ^ n a := by
  simp [Polynomial.map_sum]

open SkewGluing in
theorem phi_neutralP (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hnm : ¬ L.μ.case.IsMixed) :
    (landingNeutralP (L.anti hW)).map (phiAnti hW s t)
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((landingBaseG L s t).comp (-X)) := by
  have hA := phiGen_lowP_sum hW hca hph
  have hB := phiGen_outP_sum hW s t
  unfold landingNeutralP landingBaseG
  rw [Polynomial.map_add, map_coordSum, map_coordSum, if_neg hnm, sub_zero]
  simp only [landingX, phi_coordElt, landingPC] at hA hB ⊢
  simp only [Polynomial.add_comp, mul_add] at hA hB ⊢
  linear_combination hA + hB

open SkewGluing in
theorem phi_baseG (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hs : s ∈ lowPPositions L)
    (hnma : ¬ (L.anti hW).μ.case.IsMixed) (s₀ : ℕ) :
    (landingBaseG (L.anti hW) s₀ s).map (phiAnti hW s t)
      = C ((-1) ^ s / landingX L (.inr (.inr (.inl (.inl s))))) *
          ((landingNeutralP L).comp (-X)) := by
  have hR0 : landingX L (.inr (.inr (.inl (.inl s)))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)
  have hA := phiGen_lowG_sum hW hca hph hs hR0
  have hB := phiGen_outG_sum hW s t
  unfold landingNeutralP landingBaseG
  rw [if_neg hnma, sub_zero]
  rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, map_coordSum,
    map_coordSum]
  simp only [landingX, phi_coordElt, landingGC] at hA hB ⊢
  simp only [Polynomial.add_comp, mul_add] at hA hB ⊢
  linear_combination hA + hB

theorem scale_cancel {K : Type*} [Field K] (κ : K) (hκ : κ ≠ 0) (P G : K[X]) :
    ((Polynomial.C κ * P : K[X]) : PowerSeries K) *
        (((Polynomial.C κ * G : K[X]) : PowerSeries K))⁻¹
      = (P : PowerSeries K) * (G : PowerSeries K)⁻¹ := by
  have hC : ((Polynomial.C κ : K[X]) : PowerSeries K) = PowerSeries.C κ := by
    simp
  have hc : PowerSeries.constantCoeff (PowerSeries.C κ : PowerSeries K) ≠ 0 := by simpa using hκ
  rw [Polynomial.coe_mul, Polynomial.coe_mul, hC, PowerSeries.mul_inv_rev]
  have h1 : (PowerSeries.C κ : PowerSeries K) * (PowerSeries.C κ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ hc
  calc (PowerSeries.C κ * (P : PowerSeries K)) * ((G : PowerSeries K)⁻¹ * (PowerSeries.C κ)⁻¹)
      = ((PowerSeries.C κ) * (PowerSeries.C κ)⁻¹) * ((P : PowerSeries K) * (G : PowerSeries K)⁻¹) := by
        ring
    _ = _ := by rw [h1, one_mul]

open SkewGluing in
theorem phi_chartAlphabet (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hs : s ∈ lowPPositions L)
    (hnm : ¬ L.μ.case.IsMixed) (hnma : ¬ (L.anti hW).μ.case.IsMixed) (s₀ : ℕ) (n : ℤ) :
    phiAnti hW s t (chartAlphabet (landingNeutralP (L.anti hW)) (landingBaseG (L.anti hW) s₀ s) n)
      = chartAlphabet ((landingBaseG L s t).comp (-X)) ((landingNeutralP L).comp (-X)) n := by
  have hR0 : landingX L (.inr (.inr (.inl (.inl s)))) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero _)
  have hκ : (-1 : CoordField (LandingCoords L)) ^ s / landingX L (.inr (.inr (.inl (.inl s)))) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hR0
  unfold chartAlphabet
  split_ifs with hn
  · exact map_zero _
  · rw [← PowerSeries.coeff_map, map_mul, map_inv_ps, ← Polynomial.polynomial_map_coe,
      ← Polynomial.polynomial_map_coe, phi_neutralP hW hca hph hnm,
      phi_baseG hW hca hph hs hnma s₀, scale_cancel _ hκ]

end SkewRibbonRecognition.Comparison
