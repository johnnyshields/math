-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/PortRatio.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/PortRatio.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/PortRatio.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The port ratio of a band matrix

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; the display
`q_i = (M(B_i)^{-1})_{0,u} = ∂_{h_u} s_{B_i} / s_{B_i}`).

If one entry of a matrix is a variable `h`, the determinant is affine in `h` with slope the
corresponding cofactor, and over a field the slope divided by the determinant is the matching entry
of the inverse.  Here the entry at row `j`, column `i` is shifted by `c`: the determinant changes
by `c` times the adjugate entry `adj(M)_{i,j}` (`det_add_single_entry`), and the relative change is
`c · (M⁻¹)_{i,j}` (`port_ratio`).  The port of the paper has row residue `u` and column residue `0`,
so its ratio is `(M⁻¹)_{0,u}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Shifting one entry of a matrix changes its determinant by that entry's cofactor. -/
theorem det_add_single_entry {R : Type*} [CommRing R] (M : Matrix n n R) (i j : n) (c : R) :
    (M + Matrix.single j i c).det = M.det + c * M.adjugate i j := by
  have h1 : M + Matrix.single j i c =
      M.updateRow j (M j + c • (Pi.single i 1 : n → R)) := by
    ext a b
    by_cases ha : a = j
    · subst ha
      simp [Matrix.single_apply, Pi.single_apply, eq_comm]
    · have : j ≠ a := fun h => ha h.symm
      simp [ha, this]
  rw [h1, det_updateRow_add, det_updateRow_smul, Matrix.updateRow_eq_self,
    ← Matrix.adjugate_apply]

/-- The relative change of the determinant under a shift of one entry is `c` times the matching
entry of the inverse. -/
theorem port_ratio {K : Type*} [Field K] (M : Matrix n n K) (hM : M.det ≠ 0) (i j : n) (c : K) :
    ((M + Matrix.single j i c).det - M.det) / M.det = c * M⁻¹ i j := by
  rw [det_add_single_entry, Matrix.inv_def, Ring.inverse_eq_inv']
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

end SkewRibbonPeriod
