-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OutsideConstants.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OutsideConstants.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OutsideConstants.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWave2Const
import SkewRibbonRecognition.Comparison.KeyedCurrent

/-!
# Outside-constant pieces of the column defect

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`, `ph:gradient`.  The defect
`D = (∑ cf_x e_x) / G_0` of the column `0` has `G_0` and the shift coefficients `R_j` constant in
the outside coordinates, and the constant block `D₀` enters through `D₀⁻¹`, whose variation is
`d(D₀⁻¹) = -D₀⁻¹ (d D₀) D₀⁻¹` (`derivation_inv`).

* `partialField_baseG_zero`: `∂_o G_0 = 0` for every outside coordinate `o`.
* `partialField_returnedShift`: `∂_o` of the coefficients of the returned shift vanishes.
Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial

noncomputable local instance (priority := 2000) oreAlgOC {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

theorem partialField_baseG_zero (s t : ℕ) (o : OutIn L) :
    partialField (inCoord L o) ((landingBaseG L s t).coeff 0) = 0 := by
  classical
  rw [coeff_zero_landingBaseG]
  split_ifs
  · exact Derivation.map_one_eq_zero _
  · rw [partialField_landingX, if_neg]
    rcases o with p | g <;> simp [inCoord, landingPC, landingGC]

theorem partialField_returnedShift (s : ℕ) (o : OutIn L) (n : ℕ) :
    partialField (inCoord L o) ((returnedShift L.M L.μ.period.toNat s (landingR L)).coeff n) = 0 := by
  classical
  unfold returnedShift
  rw [coeff_sum_C_mul_X_pow, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · exact partialField_landingR o j
  · exact map_zero _

end SkewRibbonRecognition.Comparison
