-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed3Fine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed3Fine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed3Fine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed2Assembly
import SkewRibbonRecognition.Comparison.LandingCurrents

/-!
# The fine chart of a mixed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`ph:mixed-finite`): the
killing equations are read on the grade-zero chart, where every positive coarse return is scaled to
zero.  At a mixed landing the returned shift enters the denominator, `landingBaseG = baseGPoly -
returnedShift`, so the grade-zero denominator is `baseGPoly L (landingX L) t` and the grade-zero
alphabet is the image of the fine alphabet `fineH L t` under `fineMap`, exactly as for an ordinary
landing.  The mixed responses `mixedFP`, `mixedFG` of the grade-zero chart are therefore images of
mixed responses over the fine field, and so is every variation of one along a fine coordinate.

* `map_mixedFP`, `map_mixedFG`: a ring map of the coefficients carries the mixed responses of an
  alphabet with invertible fixed block to those of the image alphabet.
* `landingBaseG_mixed`: the wave-free mixed denominator is the grade-zero one minus the shift.
* `map_fineH_mixed`: the fine alphabet maps to the grade-zero mixed alphabet.
* `fine_coeffZ_mixedKindF`, `fine_der_coeffZ_mixedKindF`: the grade-zero mixed responses, and
  their variations along a fine coordinate, are images of fine ones.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries Matrix

attribute [local instance] Classical.propDecidable

section Maps

variable {K K' : Type*} [CommRing K] [CommRing K'] (φ : K →+* K') {k : ℕ}

theorem map_mixedEll (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ b : Fin k) :
    mixedEll (fun m => φ (h m)) r B₀ C₀ σ b
      = PowerSeries.map φ (mixedEll h r B₀ C₀ σ b) := by
  unfold mixedEll
  rw [fixedBlock_map, ← map_nonsing_inv (PowerSeries.map φ) _ hD]
  rfl

theorem map_mixedTheta (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (d : ℤ) :
    mixedTheta (fun m => φ (h m)) r B₀ C₀ σ d
      = PowerSeries.map φ (mixedTheta h r B₀ C₀ σ d) := by
  unfold mixedTheta
  simp only [map_sum, map_mul, map_mixedEll φ h r B₀ C₀ hD σ, respSeries_map]

/-- **A ring map carries the mixed numerator responses.** -/
theorem map_mixedFP {K : Type*} [Field K] {K' : Type*} [Field K'] (φ : K →+* K') (h : ℤ → K)
    (r : ℕ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k)
    (δ i : ℤ) :
    mixedFP (fun m => φ (h m)) r B₀ C₀ σ δ i
      = PowerSeries.map φ (mixedFP h r B₀ C₀ σ δ i) := by
  unfold mixedFP
  by_cases hb : ∃ b, B₀ b = i - δ
  · rw [dite_eq_left hb, dite_eq_left hb]
    exact map_mixedEll φ h r B₀ C₀ hD σ _
  · rw [dite_eq_right hb, dite_eq_right hb, map_zero]

/-- **A ring map carries the mixed denominator responses.** -/
theorem map_mixedFG {K : Type*} [Field K] {K' : Type*} [Field K'] (φ : K →+* K') (h : ℤ → K)
    (r : ℕ) (B₀ C₀ : Fin k → ℤ) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k)
    (δ j : ℤ) :
    mixedFG (fun m => φ (h m)) r B₀ C₀ σ δ j
      = PowerSeries.map φ (mixedFG h r B₀ C₀ σ δ j) := by
  unfold mixedFG
  rw [map_neg, map_mixedTheta φ h r B₀ C₀ hD]

end Maps

/-- The response of an input of kind `κ` at a mixed landing: `F_{P_i} = ℓ_{i - δ}` or
`F_{G_j} = -Θ_{j - δ}`. -/
noncomputable def mixedKindF {R : Type*} [Field R] {k : ℕ} (κ : Bool) (h : ℤ → R) (r : ℕ)
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (δ i : ℤ) : PowerSeries R :=
  if κ then mixedFP h r B₀ C₀ σ δ i else mixedFG h r B₀ C₀ σ δ i

/-- The fine mixed response `F_{n, i}` of an outside input `i`. -/
noncomputable def fineMixedF (L : LandingData) (t r : ℕ) (δ : ℤ) {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (σ : Fin k) (n : ℤ) (o : OutIn L) : CoordField (FineCoords L) :=
  coeffZ n (mixedKindF (inKind L o) (alphabet (fineH L t)) r B₀ C₀ σ δ (inPos L o))

theorem map_mixedKindF {K : Type*} [Field K] {K' : Type*} [Field K'] (φ : K →+* K') {k : ℕ}
    (κ : Bool) (h : ℤ → K) (r : ℕ) (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (δ i : ℤ) :
    mixedKindF κ (fun m => φ (h m)) r B₀ C₀ σ δ i
      = PowerSeries.map φ (mixedKindF κ h r B₀ C₀ σ δ i) := by
  unfold mixedKindF
  cases κ
  · simpa using map_mixedFG φ h r B₀ C₀ hD σ δ i
  · simpa using map_mixedFP φ h r B₀ C₀ hD σ δ i

variable {L : LandingData}

theorem landingBaseG_mixed (s t : ℕ) (hmix : L.μ.case.IsMixed) :
    landingBaseG L s t = baseGPoly L (landingX L) t
      - returnedShift L.M L.μ.period.toNat s (landingR L) := by
  unfold landingBaseG baseGPoly
  rw [ite_eq_left hmix]

theorem fineMap_baseGPoly (t : ℕ) :
    (fineBaseG L t).map (fineMap L) = baseGPoly L (landingX L) t := by
  simp [fineBaseG, baseGPoly, Polynomial.map_sum, fineMap_coordElt, fineEmb, landingX, landingGC]

theorem coeff_zero_baseGPoly_ne_zero (t : ℕ) : (baseGPoly L (landingX L) t).coeff 0 ≠ 0 := by
  rw [← fineMap_baseGPoly, Polynomial.coeff_map]
  exact (map_ne_zero (fineMap L)).mpr (coeff_zero_fineBaseG_ne_zero L t)

/-- The grade-zero mixed alphabet. -/
noncomputable def mixedNeutralH (L : LandingData) (t : ℕ) :
    PowerSeries (CoordField (LandingCoords L)) :=
  (landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
    (baseGPoly L (landingX L) t : PowerSeries (CoordField (LandingCoords L)))⁻¹

/-- **The fine alphabet maps to the grade-zero mixed alphabet.** -/
theorem map_fineH_mixed (t : ℕ) :
    PowerSeries.map (fineMap L) (fineH L t) = mixedNeutralH L t := by
  unfold fineH mixedNeutralH
  rw [map_mul, map_inv_of_constantCoeff_ne_zero, ← Polynomial.polynomial_map_coe,
    ← Polynomial.polynomial_map_coe, fineMap_neutralP, fineMap_baseGPoly]
  rw [Polynomial.constantCoeff_coe]
  exact coeff_zero_fineBaseG_ne_zero L t

/-- The grade-zero mixed chart has the alphabet `mixedNeutralH`. -/
theorem mixedNeutral_alphabet_eq (t : ℕ) :
    chartAlphabet (landingNeutralP L) (baseGPoly L (landingX L) t)
      = alphabet (mixedNeutralH L t) :=
  chartAlphabet_eq_alphabet _ _

/-- The fine fixed block is invertible when the grade-zero mixed one is. -/
theorem isUnit_fine_fixedBlock_mixed (t r : ℕ) {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (hD : IsUnit (fixedBlock (alphabet (mixedNeutralH L t)) r B₀ C₀).det) :
    IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det := by
  rw [← map_fineH_mixed] at hD
  have e : alphabet (PowerSeries.map (fineMap L) (fineH L t))
      = fun m => fineMap L (alphabet (fineH L t) m) := funext (alphabet_map _ _)
  rw [e, fixedBlock_map, show ((fixedBlock (alphabet (fineH L t)) r B₀ C₀).map
      (PowerSeries.map (fineMap L))).det = PowerSeries.map (fineMap L)
        (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det from
      (RingHom.map_det (PowerSeries.map (fineMap L)) _).symm] at hD
  rw [PowerSeries.isUnit_iff_constantCoeff] at hD ⊢
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at hD
  exact (isUnit_iff_ne_zero.mpr (fun h => by
    rw [h, map_zero] at hD; exact not_isUnit_zero hD))

/-- **The grade-zero mixed responses are images of fine responses.** -/
theorem fine_coeffZ_mixedKindF (t r : ℕ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (δ : ℤ)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (κ : Bool) (i n : ℤ) :
    coeffZ n (mixedKindF κ (chartAlphabet (landingNeutralP L) (baseGPoly L (landingX L) t))
        r B₀ C₀ σ δ i)
      = fineMap L (coeffZ n (mixedKindF κ (alphabet (fineH L t)) r B₀ C₀ σ δ i)) := by
  have e : alphabet (mixedNeutralH L t)
      = fun m => fineMap L (alphabet (fineH L t) m) := by
    rw [← map_fineH_mixed]; exact funext (alphabet_map _ _)
  rw [mixedNeutral_alphabet_eq, e, map_mixedKindF _ κ _ r B₀ C₀ hD, coeffZ_map]

/-- **A fine derivation of a grade-zero mixed response is the image of the fine derivation.** -/
theorem fine_der_coeffZ_mixedKindF (t r : ℕ) {k : ℕ} (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (δ : ℤ)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) r B₀ C₀).det) (c : FineCoords L)
    (κ : Bool) (i n : ℤ) :
    letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
    letI : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
    partialField (fineEmb L c) (coeffZ n (mixedKindF κ
        (chartAlphabet (landingNeutralP L) (baseGPoly L (landingX L) t)) r B₀ C₀ σ δ i))
      = fineMap L (partialField c (coeffZ n (mixedKindF κ (alphabet (fineH L t)) r B₀ C₀
          σ δ i))) := by
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  let _ : Algebra ℚ (CoordField (FineCoords L)) := OreLocalization.instAlgebra
  rw [fine_coeffZ_mixedKindF t r B₀ C₀ σ δ hD κ i n]
  exact partialField_coordMap _ _ c _

end SkewRibbonRecognition.Comparison
