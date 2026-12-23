-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveCalibCofactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveCalibCofactor.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveCalibCofactor.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The determinant of a matrix with one unsolved row

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`): at the positive section the
native vector solves every row of the row-probe matrix except the contact row `jq + τ`, whose
residual is `l_τ Y_j`.

If a vector `c` with last coordinate one satisfies `M c = r e_{i₀}`, then
`det M = (-1)^{i₀ + n} r det M'`, where `M'` deletes row `i₀` and the last column.  The cofactor
`det M'` does not involve the column that was eliminated, which is how the paper reads the
calibration off the contact residual.

**Differs from the paper's route.** The paper reads the calibration from the derivative of
`Φ_η(h_j)` in the pivot; here the determinant is expanded along the eliminated column.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [Field K] {n : ℕ}

/-- **Expansion at the unsolved row.**  If `c` has last coordinate one and `M c` vanishes off row
`i₀`, then `det M = (-1)^{i₀+n} (M c)_{i₀} det M'`, `M'` the matrix without row `i₀` and without
the last column. -/
theorem det_eq_of_mulVec_single (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (c : Fin (n + 1) → K)
    (hc : c (Fin.last n) = 1) (i₀ : Fin (n + 1)) (hrow : ∀ i, i ≠ i₀ → (M.mulVec c) i = 0) :
    M.det = (-1) ^ ((i₀ : ℕ) + n) * (M.mulVec c) i₀ *
      (M.submatrix i₀.succAbove (Fin.last n).succAbove).det := by
  set M' := M.updateCol (Fin.last n) (fun k => ∑ i, c i • M k i) with hM'
  have hdet : M'.det = M.det := by
    rw [hM', det_updateCol_sum, hc, one_smul]
  have hlast : ∀ k, M' k (Fin.last n) = (M.mulVec c) k := by
    intro k
    simp only [hM', updateCol_self, Matrix.mulVec, dotProduct, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [← hdet, det_succ_column M' (Fin.last n), Finset.sum_eq_single i₀]
  · rw [hlast, Fin.val_last]
    have hsub : M'.submatrix i₀.succAbove (Fin.last n).succAbove =
        M.submatrix i₀.succAbove (Fin.last n).succAbove := by
      ext a b
      simp [hM', Fin.succAbove_last]
    rw [hsub]
  · intro i _ hi
    rw [hlast, hrow i hi]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

end SkewRibbonPeriod
