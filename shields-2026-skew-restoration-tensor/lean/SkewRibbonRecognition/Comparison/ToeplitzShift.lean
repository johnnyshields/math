-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/ToeplitzShift.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/ToeplitzShift.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/ToeplitzShift.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.BlockToeplitz
import SkewRibbonRecognition.Comparison.KeyedCurrent

/-!
# A high wave shifts the fine variation of the section

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, proof of `ph:finite-block`, the second wave of `ph:two`):
"the high variation is exactly `u^{M-b}` times the complete fine variation, by
`dD⁻¹ = -D⁻¹ (dD) D⁻¹`".

For a derivation `d` of the coefficients, a symbol `D(u)` whose variation is a high wave
`d D = u^c E`, and its lower block Toeplitz section `T_N(D)`:

* `toeplitzSection_X_pow_mul`: the block `(j, k)` of `T_N(u^c G)` is the coefficient
  `G_{j-k-c}` for `k + c ≤ j`, and zero otherwise;
* `derMatrix_toeplitzSection_inv`: the variation of the inverse section is
  `-T_N(D⁻¹ u^c E D⁻¹)`, which vanishes on the blocks with `j - k < c` and reads the coefficient
  `[u^{j-k-c}]` of the fine variation `-D⁻¹ E D⁻¹` on the others.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {K : Type*} [CommRing K] {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
/-- **The section of a shifted symbol.** -/
theorem toeplitzSection_X_pow_mul (N c : ℕ) (G : Matrix ι κ K⟦X⟧) (j k : Fin N) (b : ι)
    (e : κ) :
    toeplitzSection N ((X : K⟦X⟧) ^ c • G) (j, b) (k, e)
      = if k.val + c ≤ j.val then coeff (j.val - k.val - c) (G b e) else 0 := by
  rw [toeplitzSection_apply, Matrix.smul_apply, smul_eq_mul, coeff_X_pow_mul']
  by_cases h : k.val + c ≤ j.val
  · rw [if_pos (show k ≤ j from Fin.le_def.mpr (by omega)), if_pos (by omega), if_pos h]
  · rw [ite_eq_right h]
    split_ifs with h1 h2 <;> first | rfl | omega

variable [Algebra ℚ K]

/-- **The variation of the inverse section under a high wave.**  If the section variation of `D`
is the section of `u^c E` and `det T_N(D)` is a unit, the variation of `T_N(D)⁻¹ = T_N(D⁻¹)` is
`-T_N(D⁻¹ u^c E D⁻¹)`. -/
theorem derMatrix_toeplitzSection_inv (d : Derivation ℚ K K) (N c : ℕ) (D E : Matrix ι ι K⟦X⟧)
    (hD : IsUnit D.det) (hT : IsUnit (toeplitzSection N D).det)
    (hvar : derMatrix d (toeplitzSection N D) = toeplitzSection N ((X : K⟦X⟧) ^ c • E)) :
    derMatrix d (toeplitzSection N D⁻¹)
      = -toeplitzSection N (D⁻¹ * ((X : K⟦X⟧) ^ c • E) * D⁻¹) := by
  rw [← toeplitzSection_inv N D hD, derivation_inv d _ hT, hvar, toeplitzSection_inv N D hD,
    toeplitzSection_mul, toeplitzSection_mul]

end SkewRibbonRecognition.Comparison
