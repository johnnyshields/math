/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HeadDevDiff.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2HeadDevSingle

/-!
# The deviation vanishes when the window blocks differ by the gauge column

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:include`: "`B - A = e f`").  `headDev_zero_of_window_diff`: if the window block of the board
at `j p` minus the first window block is `U ⊗ g` for some row `g`, with `U` the coefficient vector
of the exterior gauge, then `headDev L p w j = 0`.  This is the board-level form of `lem:include`
and does not assume that the head is a single cell.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Operators SkewRestorationClock.Cell SkewRestorationClock.Domino
  PowerSeries

theorem headDev_zero_of_window_diff {M w p j : ℕ}
    {L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField} {C I : Finset (Fin (M + 1))}
    (hL : IsPaddedInverse (mulMat M jtSeries) L C I) (h0 : (0 : Fin (M + 1)) ∉ C)
    (hwin : j * p + (w + 1) ≤ M + 1) (hw0 : 0 + (w + 1) ≤ M + 1) (hc1 : IsCut L (w + 1))
    (hca : IsCut L (j * p)) (hcb : IsCut L (j * p + (w + 1))) (g : Fin (w + 1) → LambdaField)
    (hD : blk L (j * p) (j * p) (w + 1) - blk L 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (unitU M L jtSeries)) g) :
    headDev L p w j = 0 := by
  have hU : constantCoeff (unitU M L jtSeries) ≠ 0 := by
    rw [unitU_const hL h0]; exact one_ne_zero
  have hB := blk_projOpOf L jtSeries (unitU M L jtSeries) (a := j * p) (w := w) hwin hca hcb
  have hA := blk_projOpOf L jtSeries (unitU M L jtSeries) (a := 0) (w := w) hw0
    (Operators.isCut_zero _) (by rw [zero_add]; exact hc1)
  have hB' : blk (projOp M L jtSeries) (j * p) (j * p) (w + 1) =
      mulMat w (unitU M L jtSeries)⁻¹ * blk L (j * p) (j * p) (w + 1) *
        mulMat w (jtSeries * unitU M L jtSeries) := hB
  have hA' : blk (projOp M L jtSeries) 0 0 (w + 1) =
      mulMat w (unitU M L jtSeries)⁻¹ * blk L 0 0 (w + 1) *
        mulMat w (jtSeries * unitU M L jtSeries) := hA
  refine headDev_zero_of_rank_one L p w j
    (Matrix.vecMul g (mulMat w (jtSeries * unitU M L jtSeries))) ?_
  rw [hB', hA', ← Matrix.sub_mul, ← Matrix.mul_sub, hD, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, mulMat_mulVec, PowerSeries.inv_mul_cancel _ hU]

end SkewRestorationClock.Compensation
