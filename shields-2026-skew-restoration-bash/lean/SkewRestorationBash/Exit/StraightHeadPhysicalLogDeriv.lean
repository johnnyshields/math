/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PhysicalRawShift
import SkewRestorationBash.Exit.StraightHeadJacobi

/-!
# The logarithmic derivative of a physical board determinant

For a retained physical board with rows `rows` and columns `cols`, the derivative of its
determinant in the positive raw letter `h_t` is the determinant times the trace of the inverse
against the physical shift `T_t` restricted to the board:
`∂_{h_t} det A_B = det A_B · tr (A_B⁻¹ T_t|_B)` (`a27central:identities`, the log-derivative
step), obtained from Jacobi's formula for the raw-letter derivation.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

-- Match the algebra-module instance used by the generic matrix derivative.
noncomputable local instance (priority := 1100) rawLetterIntModule'
    {K : Type*} [CommRing K] [Algebra ℤ K] :
    Module ℤ K := Algebra.toModule

/-- The logarithmic derivative of a physical board determinant in a positive raw. -/
theorem physical_board_det_logderiv {n t : ℕ} (ht : 0 < t) {I : Type*} [Fintype I]
    [DecidableEq I] (rows cols : I ↪ Fin n)
    (hu : IsUnit ((physicalRawMatrix n).submatrix rows cols).det) :
    rawLetterDerivation t ((physicalRawMatrix n).submatrix rows cols).det =
      ((physicalRawMatrix n).submatrix rows cols).det *
        Matrix.trace (((physicalRawMatrix n).submatrix rows cols)⁻¹ *
          (physicalShift n t).submatrix rows cols) := by
  have h := Matrix.derivation_det_eq_det_mul_trace (rawLetterDerivation t)
    ((physicalRawMatrix n).submatrix rows cols) hu
  have hmap : ((physicalRawMatrix n).submatrix rows cols).map (rawLetterDerivation t) =
      (physicalShift n t).submatrix rows cols := by
    rw [← matrix_derivative_physical_raw n t ht]
    rfl
  rw [hmap] at h
  exact h
