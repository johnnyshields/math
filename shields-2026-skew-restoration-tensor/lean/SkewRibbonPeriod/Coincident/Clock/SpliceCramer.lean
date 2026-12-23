-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/SpliceCramer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/SpliceCramer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/SpliceCramer.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Clock.Splice

/-!
# Coframe entries are nonzero where the exchanged board is

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "The possible common cap-normalization factor is
nonzero and identical on both cofaces."

By Cramer's rule the entry of the right coframe at a column label `C j` is minus the determinant of
the proper matrix with column `j` replaced by the border, over the proper determinant, and the
entry of the left coframe at a row label `I i` is minus the determinant with row `i` replaced by the
border.  The replaced matrices are the boards on the label sets with `C j` exchanged for `0`, and
`I i` for `N`; a nonzero sorted board makes the entry nonzero.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset Contacts Response HahnSeries Matrix

variable {n : ℕ} {I C : Fin n → ℤ} {N : ℤ} {K : Type*} [Field K]

/-- Cramer on rows: replacing row `i` by `w` gives `(w ᵥ* adjugate) i`. -/
theorem det_updateRow_eq {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m K) (i : m)
    (w : m → K) : (A.updateRow i w).det = (w ᵥ* A.adjugate) i := by
  rw [← Matrix.det_transpose, ← Matrix.updateCol_transpose, ← Matrix.cramer_apply,
    Matrix.cramer_eq_adjugate_mulVec, ← Matrix.adjugate_transpose, Matrix.mulVec_transpose]

/-- Cramer on columns: replacing column `j` by `b` gives `(adjugate *ᵥ b) j`. -/
theorem det_updateCol_eq {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m K) (j : m)
    (b : m → K) : (A.updateCol j b).det = (A.adjugate *ᵥ b) j := by
  rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]

/-- The entry `lV i` is the determinant with row `i` replaced by the border, over the proper
determinant. -/
theorem lV_mul_det (hL : ℤ → K) (hdet : (lMat I C hL).det ≠ 0) (i : Fin n) :
    lV I C N hL i * (lMat I C hL).det =
      ((lMat I C hL).updateRow i (fun j => hL (N - C j))).det := by
  rw [det_updateRow_eq]
  unfold lV
  rw [Matrix.inv_def, Matrix.vecMul_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Ring.inverse_eq_inv']
  field_simp

/-- The entry `lU j` is the determinant with column `j` replaced by the border, over the proper
determinant. -/
theorem lU_mul_det (hL : ℤ → K) (hdet : (lMat I C hL).det ≠ 0) (j : Fin n) :
    lU I C hL j * (lMat I C hL).det =
      ((lMat I C hL).updateCol j (fun i => hL (I i))).det := by
  rw [det_updateCol_eq]
  unfold lU
  rw [Matrix.inv_def, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [Ring.inverse_eq_inv']
  field_simp

end SkewRibbonPeriod
