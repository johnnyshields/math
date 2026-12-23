/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairRunDev.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairRunBoards

/-!
# First-row form and `headDev = 0`

`headDev_of_firstRow`: a plus block that is first-row-only against the initial block has `headDev = 0`.
With it the conclusion of `run_native_on_boards` (the plus block at every head `l` of the run is first-row-only
against the initial block) is `Cell.headDev LH p w l = 0`, the statement of `DoublyFreeBothZeroDev` for the
heads of a run with both corners zero.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem headDev_of_firstRow {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (p w j : ℕ) (r : Fin (w + 1) → LambdaField)
    (h : blk (projOp m L jtSeries) (j * p) (j * p) (w + 1) -
      blk (projOp m L jtSeries) 0 0 (w + 1) = Matrix.vecMulVec (e0 w) r) :
    Cell.headDev L p w j = 0 := by
  rw [Cell.headDev_eq_zero_iff]
  have h0 : (blk (projOp m L jtSeries) (j * p) (j * p) (w + 1) -
      blk (projOp m L jtSeries) 0 0 (w + 1)) 0 = r := by
    rw [h]; ext b; simp [Matrix.vecMulVec_apply, e0, Pi.single_apply]
  rw [h0, h]
  ext a b
  simp only [Matrix.vecMulVec_apply, coeffVec, e0, Pi.single_apply, coeff_one]
  by_cases ha : a = 0 <;> simp [ha, Fin.val_eq_zero_iff]

end SkewRestorationClock.Compensation
