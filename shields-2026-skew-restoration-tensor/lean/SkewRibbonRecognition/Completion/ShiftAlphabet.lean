-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ShiftAlphabet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ShiftAlphabet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ShiftAlphabet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBBlockZero
import SkewRibbonRecognition.Completion.OutsideConstants
import SkewRibbonRecognition.Completion.SeriesDerivation

/-!
# The chart alphabet at the first shift position

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`.  With `S` the returned shift
(`S = ∑_{j ≥ 1} R_j z^{s + j r}`), the wave-free chart alphabet is `h = (P_neutral + S) G⁻¹`.  At
`n = s + r` only `j = 1` reaches: `h_{s+r} = h^{neutral}_{s+r} + R_1 · [z⁰] G⁻¹`
(`landingBaseAlphabet_at_shift`).  Both `R_1` and `[z⁰] G⁻¹ = 1 / G_0` are outside constant, so the
shift moves `h_{s+r}` by an outside-constant amount (`partialField_alphabet_at_shift`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Polynomial

variable {L : LandingData}

noncomputable local instance (priority := 2000) oreAlgSA {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

theorem landingBaseAlphabet_at_shift (hmix : ¬ L.μ.case.IsMixed) (hM : 1 ≤ L.M) (s t : ℕ) :
    landingBaseAlphabet L s t (((s + L.μ.period.toNat : ℕ)) : ℤ) =
      PowerSeries.coeff (s + L.μ.period.toNat)
        ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
          landingBaseGinv (L := L) s t) +
      landingR L 1 * PowerSeries.coeff 0 (landingBaseGinv (L := L) s t) := by
  have hr := period_pos (L := L)
  rw [landingBaseAlphabet_eq_coeff, landingBaseP_eq_neutral L s hmix, Polynomial.coe_add,
    add_mul, map_add]
  congr 1
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (s + L.μ.period.toNat, 0)]
  · have h1 : ((returnedShift L.M L.μ.period.toNat s (landingR L) : Polynomial _) :
        PowerSeries (CoordField (LandingCoords L))).coeff (s + L.μ.period.toNat) = landingR L 1 := by
      rw [Polynomial.coeff_coe, show s + L.μ.period.toNat = s + 1 * L.μ.period.toNat by ring]
      exact coeff_returnedShift_at L.M L.μ.period.toNat s _ hr (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩)
    rw [h1]
  · intro p hp hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp1 : p.1 ≠ s + L.μ.period.toNat := fun h => hne (Prod.ext h (by omega))
    have : ((returnedShift L.M L.μ.period.toNat s (landingR L) : Polynomial _) :
        PowerSeries (CoordField (LandingCoords L))).coeff p.1 = 0 := by
      rw [Polynomial.coeff_coe]
      refine coeff_returnedShift_of_not L.M L.μ.period.toNat s _ fun j hj h => ?_
      have hj1 := (Finset.mem_Icc.mp hj).1
      have : L.μ.period.toNat ≤ j * L.μ.period.toNat := by nlinarith
      rcases Nat.lt_or_ge j 2 with h2 | h2
      · exact hp1 (by rw [h, show j = 1 by omega]; ring)
      · have : 2 * L.μ.period.toNat ≤ j * L.μ.period.toNat := Nat.mul_le_mul_right _ h2
        have : p.1 ≤ s + L.μ.period.toNat := by omega
        omega
    rw [this, zero_mul]
  · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h


theorem partialField_alphabet_at_shift (hmix : ¬ L.μ.case.IsMixed) (hM : 1 ≤ L.M) (s t : ℕ)
    (o : OutIn L) :
    partialField (inCoord L o) (landingBaseAlphabet L s t (((s + L.μ.period.toNat : ℕ)) : ℤ)) =
      partialField (inCoord L o) (PowerSeries.coeff (s + L.μ.period.toNat)
        ((landingNeutralP L : PowerSeries (CoordField (LandingCoords L))) *
          landingBaseGinv (L := L) s t)) := by
  have h0 : PowerSeries.coeff 0 (landingBaseGinv (L := L) s t) =
      ((landingBaseG L s t).coeff 0)⁻¹ := by
    unfold landingBaseGinv
    rw [PowerSeries.coeff_inv]; simp only [if_true]
    rfl
  rw [landingBaseAlphabet_at_shift hmix hM, map_add, Derivation.leibniz, h0,
    partialField_landingR o 1]
  have : partialField (inCoord L o) (((landingBaseG L s t).coeff 0)⁻¹) = 0 := by
    rw [Derivation.leibniz_inv, partialField_baseG_zero]; simp
  rw [this]; simp

end SkewRibbonRecognition.Comparison
