-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SeriesDerivation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SeriesDerivation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SeriesDerivation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.KeyedCurrent
import SkewRibbonRecognition.Comparison.LandingPulses

/-!
# Derivations of power series and the chart alphabet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`.  A derivation `d` of a field `F`
acts on power series coefficientwise (`dser`), obeys the product rule (`dser_mul`), and for `H G = P`
with `G` a unit gives `d H = (d P - H d G) G⁻¹` (`dser_quotient`).  For the wave-free chart
alphabet `h = P / G` this is the variation `∂_c h_n` of a chart letter in a coordinate `c`
(`partialField_landingBaseAlphabet`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

section Generic

variable {F : Type*} [Field F] [Algebra ℚ F] (d : Derivation ℚ F F)

/-- The coefficientwise image of a power series under a derivation. -/
noncomputable def dser (f : F⟦X⟧) : F⟦X⟧ := PowerSeries.mk fun n => d (PowerSeries.coeff n f)

theorem coeff_dser (f : F⟦X⟧) (n : ℕ) : PowerSeries.coeff n (dser d f) = d (PowerSeries.coeff n f) := by
  simp [dser]

theorem dser_mul (f g : F⟦X⟧) : dser d (f * g) = dser d f * g + f * dser d g := by
  ext n
  simp only [coeff_dser, PowerSeries.coeff_mul, map_add, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_; ring

theorem dser_add (f g : F⟦X⟧) : dser d (f + g) = dser d f + dser d g := by
  ext n; simp [coeff_dser]

theorem dser_quotient (H G P Ginv : F⟦X⟧) (hHG : H * G = P) (hinv : G * Ginv = 1) :
    dser d H = (dser d P - H * dser d G) * Ginv := by
  have h := congrArg (dser d) hHG
  rw [dser_mul] at h
  have : dser d H = dser d H * (G * Ginv) := by rw [hinv, mul_one]
  rw [this]
  have h2 : dser d H * G = dser d P - H * dser d G := by rw [← h]; ring
  rw [← h2]; ring

end Generic


section Chart

noncomputable local instance (priority := 2000) oreAlgSD {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

theorem landingBaseAlphabet_eq_coeff (s t : ℕ) (n : ℕ) :
    landingBaseAlphabet L s t (n : ℤ) = PowerSeries.coeff n
      ((landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) *
        landingBaseGinv (L := L) s t) := by
  unfold landingBaseAlphabet chartAlphabet landingBaseGinv
  simp

/-- **The variation of a chart letter.**  For `h = P / G` the wave-free chart alphabet and any
coordinate `c`, `∂_c h_n = [z^n] ((∂_c P - H ∂_c G) G⁻¹)` with `H = P G⁻¹`. -/
theorem partialField_landingBaseAlphabet (s t : ℕ) (c : LandingCoords L) (n : ℕ) :
    partialField c (landingBaseAlphabet L s t (n : ℤ)) = PowerSeries.coeff n
      ((dser (partialField c) (landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) -
        ((landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) *
            landingBaseGinv (L := L) s t) *
          dser (partialField c) (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))) *
        landingBaseGinv (L := L) s t) := by
  have hHG : ((landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) *
      landingBaseGinv (L := L) s t) * (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))
      = (landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) := by
    rw [mul_assoc, landingBaseGinv_mul, mul_one]
  have hinv : (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L))) *
      landingBaseGinv (L := L) s t = 1 := by
    rw [mul_comm]; exact landingBaseGinv_mul s t
  rw [← dser_quotient (partialField c) _ _ _ _ hHG hinv, coeff_dser, landingBaseAlphabet_eq_coeff]

end Chart

end SkewRibbonRecognition.Comparison
