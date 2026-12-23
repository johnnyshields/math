-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ShiftFreeLetters.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ShiftFreeLetters.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ShiftFreeLetters.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ShiftAlphabet

/-!
# The outside derivatives of the chart letters do not see the returned shift

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`.  An outside coordinate `o` sits
at a position `> v` (`outsidePosP_gt`, `outsidePosG_gt`), so `∂_o` of the denominator and of its
inverse vanish on the coefficients `≤ v`.  The returned shift starts at `s + r`, and a letter
`h_n` with `n ≤ r + v` reads the inverse only at coefficients `n - s - jr ≤ v` against the shift.
Hence the shift contributes only outside-constant terms to `∂_o h_n`.

* `partialField_baseG_low`: `∂_o G_k = 0` for `k ≤ v`.
* `dser_Ginv`: `d (G⁻¹) = - G⁻¹ G⁻¹ d G` coefficientwise.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Polynomial

variable {L : LandingData}

noncomputable local instance (priority := 2000) oreAlgSF {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

theorem partialField_baseG_low (s t : ℕ) (o : OutIn L) (k : ℕ) (hk : (k : ℤ) ≤ L.μ.width) :
    partialField (inCoord L o) ((landingBaseG L s t).coeff k) = 0 := by
  classical
  rcases o with p | g
  · exact landingOutDer_baseG s t p k
  · unfold landingBaseG
    rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add, map_sub, map_add, map_add,
      der_coeff_lowG t _ (fun m h => by simp [inCoord, landingGC] at h),
      der_coeff_retG s _ (fun m h => by simp [inCoord, landingGC] at h), Polynomial.coeff_X_pow]
    have h2 := der_coeff_sum_single L (Finset.univ : Finset (OutsideG L.μ.E L.μ.width))
      (landingGC L) (fun q => q.val.toNat) g (Finset.mem_univ _)
      (fun q _ h => by simpa [landingGC] using h) k
    have hg : (L.μ.width : ℤ) < g.val := outsidePosG_gt (L := L) g
    have hne : k ≠ g.val.toNat := by omega
    have e : inCoord L (Sum.inr g : OutIn L) = landingGC L g := rfl
    rw [e] at *
    have e2 : partialField (landingGC L g) ((∑ g : OutsideG L.μ.E L.μ.width,
        Polynomial.C (landingX L (landingGC L g)) * Polynomial.X ^ g.val.toNat).coeff k) = 0 := by
      rw [h2, if_neg hne]
    rw [e2]
    split_ifs <;> simp


theorem dser_inv_low {F : Type*} [Field F] [Algebra ℚ F] (d : Derivation ℚ F F) (G Gi : F⟦X⟧)
    (hGi : G * Gi = 1) (v : ℕ) (hG : ∀ c ≤ v, d (PowerSeries.coeff c G) = 0) (k : ℕ) (hk : k ≤ v) :
    d (PowerSeries.coeff k Gi) = 0 := by
  have h1 : dser d G * Gi + G * dser d Gi = 0 := by
    have := congrArg (dser d) hGi
    rw [dser_mul] at this
    have h1 : dser d (1 : F⟦X⟧) = 0 := by ext n; simp [coeff_dser, PowerSeries.coeff_one]; split_ifs <;> simp
    rw [h1] at this; exact this
  have h2 : dser d Gi = -(Gi * (dser d G * Gi)) := by
    have : dser d Gi = Gi * (G * dser d Gi) := by
      rw [← mul_assoc, mul_comm Gi G, hGi, one_mul]
    rw [this]
    have : G * dser d Gi = -(dser d G * Gi) := eq_neg_of_add_eq_zero_right h1
    rw [this]; ring
  have hdG : ∀ m ≤ v, PowerSeries.coeff m (dser d G * Gi) = 0 := by
    intro m hm
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq' := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    rw [coeff_dser, hG q.1 (by omega), zero_mul]
  have h3 := congrArg (PowerSeries.coeff k) h2
  rw [← coeff_dser, h3, map_neg, PowerSeries.coeff_mul]
  refine neg_eq_zero.mpr (Finset.sum_eq_zero fun p hp => ?_)
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [hdG p.2 (by omega), mul_zero]


/-- **The outside derivative of a chart letter does not see the returned shift.**  For a non-mixed
finer and `n ≤ r + v`, `∂_o h_n` of the wave-free chart alphabet equals `∂_o` of the neutral
coefficient `[z^n](P_neutral G⁻¹)`.  The shift contributes `∑_j R_j [z^{n-s-jr}] G⁻¹` with
`n - s - jr ≤ v`, where `G⁻¹` has outside-constant coefficients. -/
theorem partialField_alphabet_shift_free (hmix : ¬ L.μ.case.IsMixed) (s t : ℕ) (o : OutIn L)
    (n : ℕ) (hn : (n : ℤ) ≤ L.μ.period.toNat + L.μ.width) :
    partialField (inCoord L o) (landingBaseAlphabet L s t (n : ℤ)) =
      partialField (inCoord L o) (PowerSeries.coeff n
        ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
          landingBaseGinv (L := L) s t)) := by
  have hv := (show (0 : ℤ) ≤ L.μ.width by positivity)
  rw [landingBaseAlphabet_eq_coeff, landingBaseP_eq_neutral L s hmix, Polynomial.coe_add,
    add_mul, map_add, map_add]
  suffices h : partialField (inCoord L o) (PowerSeries.coeff n
      ((returnedShift L.M L.μ.period.toNat s (landingR L) : PowerSeries (CoordField (LandingCoords L))) *
        landingBaseGinv (L := L) s t)) = 0 by rw [h, add_zero]
  rw [PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [Derivation.leibniz]
  simp only [smul_eq_mul]
  have hR : partialField (inCoord L o) (PowerSeries.coeff p.1
      (returnedShift L.M L.μ.period.toNat s (landingR L) : PowerSeries (CoordField (LandingCoords L))))
      = 0 := by
    rw [Polynomial.coeff_coe]; exact partialField_returnedShift s o p.1
  rw [hR, mul_zero, add_zero]
  by_cases hz : (returnedShift L.M L.μ.period.toNat s (landingR L)).coeff p.1 = 0
  · rw [Polynomial.coeff_coe, hz, zero_mul]
  · have hmem : ∃ j ∈ Finset.Icc 1 L.M, p.1 = s + j * L.μ.period.toNat := by
      by_contra hno
      push Not at hno
      exact hz (coeff_returnedShift_of_not L.M L.μ.period.toNat s _ fun j hj h => hno j hj h)
    obtain ⟨j, hj, hp1⟩ := hmem
    have hj1 := (Finset.mem_Icc.mp hj).1
    have hr := period_pos (L := L)
    have : L.μ.period.toNat ≤ j * L.μ.period.toNat := by nlinarith
    have hp2 : (p.2 : ℤ) ≤ L.μ.width := by omega
    have hlow : partialField (inCoord L o) (PowerSeries.coeff p.2 (landingBaseGinv (L := L) s t)) = 0 :=
      dser_inv_low (partialField (inCoord L o))
        (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))
        (landingBaseGinv (L := L) s t) (by rw [mul_comm]; exact landingBaseGinv_mul s t)
        L.μ.width
        (fun c hc => by
          rw [Polynomial.coeff_coe]
          exact partialField_baseG_low s t o c (by omega)) p.2 (by omega)
    rw [hlow, mul_zero]

end SkewRibbonRecognition.Comparison
