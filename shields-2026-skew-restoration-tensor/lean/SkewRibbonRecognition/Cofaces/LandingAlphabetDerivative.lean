-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingAlphabetDerivative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingAlphabetDerivative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingAlphabetDerivative.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CofaceDerivative
import SkewRibbonRecognition.Cofaces.LandingF1Ord
import SkewRibbonRecognition.Comparison.LandingCurrents

/-!
# The derivative of the wave-free alphabet along an outside denominator coordinate

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:ordinary-pair`).

* `landingBaseAlphabet_der_G`: outside the mixed case, the outside denominator coordinate of
  position `e` moves the letter `h_n` of the wave-free alphabet by the coefficient of `u^{n - e}`
  in `-P G⁻¹ G⁻¹` (and moves no letter of negative index).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Polynomial

variable {L : LandingData}

/-- **An outside denominator coordinate shifts the wave-free alphabet by `-u^e P G⁻¹ G⁻¹`.** -/
theorem landingBaseAlphabet_der_G (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed)
    (g : OutsideG L.μ.E L.μ.width) (n : ℤ) :
    partialField (landingGC L g) (landingBaseAlphabet L s t n) =
      if n < 0 then 0 else
        PowerSeries.coeff n.toNat (PowerSeries.X ^ g.val.toNat *
          -((landingBaseP L s : PowerSeries (CoordField (LandingCoords L))) *
            landingBaseGinv (L := L) s t * landingBaseGinv (L := L) s t)) := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  by_cases hn : n < 0
  · simp [landingBaseAlphabet, chartAlphabet, hn]
  · have hP : ∀ m, partialField (landingGC L g)
        (PowerSeries.coeff m (landingBaseP L s : PowerSeries (CoordField (LandingCoords L)))) =
        if m = g.val.toNat then (if false then 1 else 0) else 0 := fun m => by
      rw [Polynomial.coeff_coe, der_coeff_landingBaseP s _ (fun _ h => by simp [landingGC] at h)
        (fun _ h => by simp [landingPC, landingGC] at h) (fun _ h => by simp [landingGC] at h)]
      split_ifs <;> simp_all
    have hG := fun m => inDer_baseG (L := L) s t hmix (.inr g) m
    have hk := serDer_kind (partialField (landingGC L g)) false
      (landingBaseP L s : PowerSeries (CoordField (LandingCoords L)))
      (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))
      (landingBaseGinv (L := L) s t) g.val.toNat (landingBaseGinv_mul s t) hP
      (fun m => by
        rw [Polynomial.coeff_coe]
        have := hG m
        simpa [inCoord, inPos, inKind] using this)
    have h2 := congrArg (PowerSeries.coeff n.toNat) hk
    rw [coeff_serDer] at h2
    simp only [landingBaseAlphabet, chartAlphabet, hn, ite_false]
    have e : ((landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))⁻¹) =
        landingBaseGinv (L := L) s t := rfl
    rw [e, h2]
    simp [kindS]

end SkewRibbonRecognition
