/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyGauge.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyBlocks

/-!
# The two gauges of the proper cell projection

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`lem:cell-blocks`): the intrinsic cell input `U_A` and the input `U` of the board differ by
the quotient `Q = U_A / U = 1 + z^p d` through degree `p + w`.

`pCell` is the proper projection of the cell `[g, y]` in the gauge of the cell input,
`T(1/U_A) C T(H U_A)`, the projection of the child board.  `properP` is the same compression in
the gauge `U` of the board.  `properP_gauge`: `properP = T(Q) pCell T(Q⁻¹)`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {n : ℕ}

/-- The proper projection of the cell `[g, y]` in the gauge of the cell input `U_A`. -/
noncomputable def pCell (H : K⟦X⟧) (L : Matrix (Fin n) (Fin n) K) (g y : Fin n) :
    Matrix (Fin n) (Fin n) K :=
  toep n (compU H L g y)⁻¹ * compInv L g y * toep n (H * compU H L g y)

/-- **The two gauges differ by conjugation with `T(Q)`**, `Q = U_A / U`. -/
theorem properP_gauge [NeZero n] {H : K⟦X⟧} {L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    {g y : Fin n} (h : CompData (toep n H) L C I g y) :
    properP H L g y =
      toep n (compU H L g y * (uSer H L)⁻¹) * pCell H L g y *
        toep n (uSer H L * (compU H L g y)⁻¹) := by
  have hA : constantCoeff (compU H L g y) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_compU_zero h]; exact one_ne_zero
  have hAA : compU H L g y * (compU H L g y)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ hA
  have e1 : (uSer H L)⁻¹ = (compU H L g y * (uSer H L)⁻¹) * (compU H L g y)⁻¹ := by
    calc (uSer H L)⁻¹ = (uSer H L)⁻¹ * (compU H L g y * (compU H L g y)⁻¹) := by rw [hAA, mul_one]
      _ = _ := by ring
  have e2 : H * uSer H L = (H * compU H L g y) * (uSer H L * (compU H L g y)⁻¹) := by
    calc H * uSer H L = H * (compU H L g y * (compU H L g y)⁻¹) * uSer H L := by rw [hAA, mul_one]
      _ = _ := by ring
  have h1 : toep n (uSer H L)⁻¹ =
      toep n (compU H L g y * (uSer H L)⁻¹) * toep n (compU H L g y)⁻¹ := by
    rw [← toep_mul, ← e1]
  have h2 : toep n (H * uSer H L) =
      toep n (H * compU H L g y) * toep n (uSer H L * (compU H L g y)⁻¹) := by
    rw [← toep_mul, ← e2]
  unfold properP pCell
  rw [h1, h2]
  simp only [Matrix.mul_assoc]

end SkewRestorationClock.Cell
