-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed5Shift.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed5Shift.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed5Shift.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed5Units

/-!
# The returned shift does not touch the letters below the period

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:source-chart` (`ph:mixed-source-chart`):
the mixed denominator of the actual chart is the grade-zero denominator minus the returned terms
`z^s (R(z^r) - R_0)`, all of degree at least `r`.  So the letters of the actual wave-free alphabet
agree with those of the grade-zero mixed alphabet below `r`
(`landingBaseAlphabet_eq_mixedNeutralH`), and the fixed block of the actual wave-free alphabet at
the native lists is a unit (`mixed_landing_hD`), the input `hD` of `mixedShape_of_landing`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

attribute [local instance] Classical.propDecidable

variable {L : LandingData}

/-- **The returned shift is divisible by `z^r`.** -/
theorem returnedShift_eq_X_pow_mul {K : Type*} [CommRing K] (M r s : ℕ) (R : ℕ → K) :
    returnedShift M r s R =
      (Polynomial.X : K[X]) ^ r * ∑ j ∈ Finset.Icc 1 M, Polynomial.C (R j) *
        Polynomial.X ^ (s + (j - 1) * r) := by
  unfold returnedShift
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨hj1, -⟩ := Finset.mem_Icc.mp hj
  have : s + j * r = r + (s + (j - 1) * r) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  rw [this, pow_add]
  ring

/-- **Letters below the period are unchanged by a shift divisible by `z^r`.** -/
theorem coeff_mul_inv_sub_of_dvd {K : Type*} [Field K] (P G T : PowerSeries K) (r n : ℕ)
    (hG : PowerSeries.constantCoeff G ≠ 0)
    (hG' : PowerSeries.constantCoeff (G - (PowerSeries.X : PowerSeries K) ^ r * T) ≠ 0)
    (hn : n < r) :
    PowerSeries.coeff n (P * (G - (PowerSeries.X : PowerSeries K) ^ r * T)⁻¹) =
      PowerSeries.coeff n (P * G⁻¹) := by
  set G' := G - (PowerSeries.X : PowerSeries K) ^ r * T
  have h1 : G⁻¹ * G = 1 := PowerSeries.inv_mul_cancel _ hG
  have h2 : G'⁻¹ * G' = 1 := PowerSeries.inv_mul_cancel _ hG'
  have h3 : G'⁻¹ - G⁻¹ = (PowerSeries.X : PowerSeries K) ^ r * (G⁻¹ * G'⁻¹ * T) := by
    have e : G'⁻¹ - G⁻¹ = G⁻¹ * G'⁻¹ * (G - G') := by
      calc G'⁻¹ - G⁻¹ = G'⁻¹ * (G⁻¹ * G) - (G'⁻¹ * G') * G⁻¹ := by rw [h1, h2]; ring
        _ = _ := by ring
    rw [e]
    simp only [G']
    ring
  have : P * G'⁻¹ = P * G⁻¹ + (PowerSeries.X : PowerSeries K) ^ r * (P * (G⁻¹ * G'⁻¹ * T)) := by
    have := congrArg (P * ·) h3
    simp only [mul_sub] at this
    linear_combination this
  rw [this, map_add, PowerSeries.coeff_X_pow_mul', if_neg (by omega), add_zero]

variable {s t : ℕ}

/-- **The actual wave-free alphabet agrees with the grade-zero mixed alphabet below `r`.** -/
theorem landingBaseAlphabet_eq_mixedNeutralH (hmix : L.μ.case.IsMixed) (n : ℤ)
    (hn : n < L.μ.period) :
    landingBaseAlphabet L s t n = alphabet (mixedNeutralH L t) n := by
  obtain ⟨hr1, -⟩ := period_span L.legal
  unfold landingBaseAlphabet
  rw [chartAlphabet_eq_alphabet, landingBaseP_mixed s hmix, landingBaseG_mixed s t hmix]
  unfold mixedNeutralH alphabet
  split_ifs with h0
  · have hT := returnedShift_eq_X_pow_mul L.M L.μ.period.toNat s (landingR (L := L))
    set T : (CoordField (LandingCoords L))[X] := ∑ j ∈ Finset.Icc 1 L.M,
      C (landingR (L := L) j) * (X : (CoordField (LandingCoords L))[X])
        ^ (s + (j - 1) * L.μ.period.toNat) with hTdef
    have hcast : ((baseGPoly L (landingX L) t - returnedShift L.M L.μ.period.toNat s
        (landingR (L := L)) : (CoordField (LandingCoords L))[X]) :
        PowerSeries (CoordField (LandingCoords L))) =
        (baseGPoly L (landingX L) t : PowerSeries (CoordField (LandingCoords L))) -
          (PowerSeries.X : PowerSeries (CoordField (LandingCoords L))) ^ L.μ.period.toNat * (T : PowerSeries (CoordField (LandingCoords L))) := by
      rw [hT, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
    have hr0 : L.μ.period.toNat ≠ 0 := by omega
    have hG : PowerSeries.constantCoeff
        (baseGPoly L (landingX L) t : PowerSeries (CoordField (LandingCoords L))) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
      exact coeff_zero_baseGPoly_ne_zero t
    have hG' : PowerSeries.constantCoeff
        ((baseGPoly L (landingX L) t : PowerSeries (CoordField (LandingCoords L))) -
          (PowerSeries.X : PowerSeries (CoordField (LandingCoords L))) ^ L.μ.period.toNat * (T : PowerSeries (CoordField (LandingCoords L)))) ≠ 0 := by
      rw [map_sub, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow hr0, zero_mul, sub_zero]
      exact hG
    rw [hcast]
    exact coeff_mul_inv_sub_of_dvd _ _ _ _ _ hG hG' (by omega)
  · rfl

/-- **`hD` of `mixedShape_of_landing`**: the fixed block of the actual wave-free alphabet at the
native lists of a mixed landing is invertible. -/
theorem mixed_landing_hD (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    IsUnit (fixedBlock (landingBaseAlphabet L s t) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card)).det := by
  have hmix : L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hr1, -⟩ := period_span L.legal
  have nl := mixedListFacts hc hph
  have hu := (mixed_landing_units hc hph).1
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  rw [hB, hC] at hu
  rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det] at hu ⊢
  have hlt : ∀ i, listOf (landingRows L) (landingRows L).card i < L.μ.period := fun i => by
    have := (Finset.mem_filter.mp ((nl.hρ _).mpr ⟨i, rfl⟩)).2
    rw [← nl.hB i]; exact this
  have hge : ∀ j, 0 ≤ listOf (landingColsMix L s t) (landingRows L).card j := fun j => by
    rw [← nl.hC j]; positivity
  convert hu using 2
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, fixedBlock, Matrix.of_apply, respSeries,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, Nat.cast_zero,
    zero_mul, zero_add]
  exact landingBaseAlphabet_eq_mixedNeutralH hmix _ (by have := hlt i; have := hge j; omega)

end SkewRibbonRecognition.Comparison
