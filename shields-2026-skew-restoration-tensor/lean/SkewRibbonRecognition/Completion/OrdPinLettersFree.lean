-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinLettersFree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinLettersFree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinLettersFree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ShiftFreeLetters
import SkewRibbonRecognition.Comparison.LandingWaves

/-!
# The low letters of the neutral chart do not see the outside coordinates

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: an outside coordinate sits at a
position `> v`, so every outside derivative kills the coefficients `≤ v` of the neutral numerator,
of the denominator, and of its inverse, and hence the letters `h_n` with `n ≤ v`.

* `partialField_neutralP_low`, `letters_outside_free`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Polynomial

variable {L : LandingData}

noncomputable local instance (priority := 2000) oreAlgLF {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

theorem partialField_neutralP_low (o : OutIn L) (k : ℕ) (hk : (k : ℤ) ≤ L.μ.width) :
    partialField (inCoord L o) ((landingNeutralP L).coeff k) = 0 := by
  classical
  rcases o with p | g
  · rw [show inCoord L (Sum.inl p) = landingPC L p from rfl, landingOutDer_neutralP, if_neg]
    have := outsidePosP_gt (L := L) p
    simp only [outsidePosP] at this
    omega
  · unfold landingNeutralP
    rw [Polynomial.coeff_add, Polynomial.finset_sum_coeff, Polynomial.finset_sum_coeff, map_add,
      map_sum, map_sum]
    have h1 : ∀ x ∈ lowPPositions L, partialField (inCoord L (Sum.inr g))
        ((Polynomial.C (landingX L (.inr (.inr (.inl (.inl x))))) *
          (Polynomial.X : (CoordField (LandingCoords L))[X]) ^ x).coeff k) = 0 := by
      intro x _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs
      · unfold landingX; rw [mul_one, partialField_coordElt]; simp [inCoord, landingGC]
      · simp
    have h2 : ∀ x : OutsideP L.μ.E L.μ.width, partialField (inCoord L (Sum.inr g))
        ((Polynomial.C (landingX L (landingPC L x)) *
          (Polynomial.X : (CoordField (LandingCoords L))[X]) ^ x.val.toNat).coeff k) = 0 := by
      intro x
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs
      · unfold landingX; rw [mul_one, partialField_coordElt]; simp [inCoord, landingGC, landingPC]
      · simp
    rw [Finset.sum_eq_zero h1, Finset.sum_eq_zero (fun x _ => h2 x), add_zero]

theorem letters_outside_free (o : OutIn L) (s t : ℕ) (n : ℕ) (hn : (n : ℤ) ≤ L.μ.width) :
    partialField (inCoord L o)
      (chartAlphabet (landingNeutralP L) (landingBaseG L s t) (n : ℤ)) = 0 := by
  unfold chartAlphabet
  rw [if_neg (by omega), Int.toNat_natCast, PowerSeries.coeff_mul, map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hGi : partialField (inCoord L o) (PowerSeries.coeff p.2 (landingBaseGinv (L := L) s t)) = 0 :=
    dser_inv_low (partialField (inCoord L o))
      (landingBaseG L s t : PowerSeries (CoordField (LandingCoords L)))
      (landingBaseGinv (L := L) s t) (by rw [mul_comm]; exact landingBaseGinv_mul s t)
      L.μ.width (fun c hc => by
        rw [Polynomial.coeff_coe]; exact partialField_baseG_low s t o c (by omega)) p.2 (by omega)
  have hP : partialField (inCoord L o) (PowerSeries.coeff p.1
      (landingNeutralP L : PowerSeries (CoordField (LandingCoords L)))) = 0 := by
    rw [Polynomial.coeff_coe]; exact partialField_neutralP_low o p.1 (by omega)
  rw [Derivation.leibniz]
  unfold landingBaseGinv at hGi
  simp only [smul_eq_mul, hGi, hP, mul_zero, add_zero]
end SkewRibbonRecognition.Comparison
