-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed6Twist.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed6Twist.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed6Twist.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed5Block

/-!
# Variations of the clock substitution along the fine coordinates

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block` (`ph:mixed-finite`): the
substitution `ψ = mixedTwistMap` of the clock `G'_s ↦ G'_s - ∑ R_ℓ u^ℓ` commutes with the variation
along every fine coordinate other than the clock itself, coefficientwise.

* `der_coeff_mixedTwistMap_fine`: for a fine coordinate `c ≠ G'_s`, the variation of
  `[u^q] ψ(x)` along the image of `c` is `[u^q] ψ(∂_c x)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing MvPolynomial

attribute [local instance] Classical.propDecidable

variable {L : LandingData}

/-- **The clock substitution commutes with the variation along a non-clock fine coordinate.** -/
theorem der_coeff_mixedTwistMap_fine (s : ℕ) (c₀ : FineCoords L) (hne : c₀ ≠ clockG L s)
    (x : CoordField (FineCoords L)) (q : ℕ) :
    partialField (fineEmb L c₀) (PowerSeries.coeff q (mixedTwistMap L s x))
      = PowerSeries.coeff q (mixedTwistMap L s (partialField c₀ x)) := by
  classical
  have hu0 := mixedCoord_unit L s
  have hglob : ∀ p : MvPolynomial (FineCoords L) ℚ, mixedTwistMap L s (algebraMap _ _ p)
      = MvPolynomial.aeval (mixedCoord L s) p := fun p => wholeSubst_algebraMap _ _ p
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have hA : ∀ p : MvPolynomial (FineCoords L) ℚ, MvPolynomial.aeval (mixedCoord L s) p
      = mixedTwistMap L s (algebraMap _ _ p) := by
    intro p
    rw [hglob]
    simp only [MvPolynomial.aeval_def]
    exact congrArg (fun g => MvPolynomial.eval₂Hom g (mixedCoord L s) p) (RingHom.ext_rat _ _)
  have hu : ∀ p ∈ nonZeroDivisors (MvPolynomial (FineCoords L) ℚ),
      IsUnit (MvPolynomial.aeval (mixedCoord L s) p) := by
    intro p hp
    rw [hA, hglob]; exact hu0 p hp
  have e : mixedTwistMap L s = wholeSubst (MvPolynomial.aeval (mixedCoord L s)) hu :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (FineCoords L) ℚ))
      (RingHom.ext fun p => by
        show mixedTwistMap L s (algebraMap _ _ p)
          = wholeSubst (MvPolynomial.aeval (mixedCoord L s)) hu (algebraMap _ _ p)
        rw [wholeSubst_algebraMap, hA])
  set D := partialField (fineEmb L c₀) with hDdef
  have hCD : ∀ a, serDer D (PowerSeries.C a) = PowerSeries.C (D a) := by
    intro a; ext n; rw [coeff_serDer, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs <;> simp
  have hT : serDer D (returnedTail L) = 0 := by
    ext n
    rw [coeff_serDer, returnedTail, map_sum, map_sum, map_zero]
    refine Finset.sum_eq_zero fun ℓ _ => ?_
    rw [PowerSeries.coeff_C_mul_X_pow]
    split_ifs
    · rw [hDdef, show landingR L ℓ = landingX L (.inr (.inr (.inr ℓ))) from rfl,
        partialField_landingX, if_neg ((mem_range_fineEmb L _).1 ⟨c₀, rfl⟩ ℓ)]
    · exact map_zero _
  have hf : ∀ c : FineCoords L, serDer D (mixedCoord L s c)
      = if c = c₀ then 1 else 0 := by
    intro c
    rw [mixedCoord, map_sub, hCD, hDdef, partialField_coordElt]
    have hiff : fineEmb L c₀ = fineEmb L c ↔ c = c₀ := by
      exact ⟨fun h => (fineEmb_injective L h).symm, fun h => h ▸ rfl⟩
    by_cases hc : c = c₀
    · have hnc : c ≠ clockG L s := hc ▸ hne
      rw [if_pos (hiff.mpr hc), if_pos hc, if_neg hnc, map_zero, sub_zero, map_one]
    · rw [if_neg (fun h => hc (hiff.mp h)), if_neg hc, map_zero, zero_sub]
      split_ifs
      · rw [hT, neg_zero]
      · simp
  have := derivation_wholeSubst_single (mixedCoord L s) hu (serDer D) c₀ hf x
  rw [← coeff_serDer, e, this]

end SkewRibbonRecognition.Comparison
