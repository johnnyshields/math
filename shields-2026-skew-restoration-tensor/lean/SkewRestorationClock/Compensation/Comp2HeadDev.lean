/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HeadDev.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2PairMark
import SkewRestorationClock.Cell.CopyPair

/-!
# The row-deleted deviations `X_j` of the heads of a mate

`prop:admission`, «Two free first heads»: `B_j^+ = A_+ + e f_j^+ + X_j` with `e_0^t X_j = 0`.

* `headDev M L p w j`: the deviation `X_j`, the block of `projOp` of the board `L` at the window
  `j p` minus the initial block, with its first row deleted.
* `headDev_eq_zero_iff`: `X_j = 0` is `B_j - A = e ⊗ (B_j - A)_0`.
* `headDev_one_zero_iff`: with the initial block of zero first row, `X_1 = 0` is the hypothesis
  `hX` of `terminalInInitial_of_x1_zero`.
* `headDev_dichotomy`: the dichotomy of the free first heads from `X_a = 0` at the start index `a`.
* `headDev_zero_of_cellBlocks`: `X_a = 0` at the start `a p` of a cell from `eq:cell-blocks`
  (`Cell.CellBlocksEq`, produced by `Cell.cell_blocks_pair`), given the identifications of its heads
  with the blocks of `projOp` at `0` and `a p`.
* `pairMate_headDev_one`: `X_1 = 0` at the `N = 20` mate.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words Matrix PowerSeries

/-- The deviation `X_j` of the plus head at the window `j p`: the block of `projOp` at `j p` minus
the initial block, first row deleted. -/
noncomputable def headDev {M : ℕ} (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField)
    (p w j : ℕ) : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
  (Operators.blk (projOp M L jtSeries) (j * p) (j * p) (w + 1) -
      Operators.blk (projOp M L jtSeries) 0 0 (w + 1)) -
    Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
      ((Operators.blk (projOp M L jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp M L jtSeries) 0 0 (w + 1)) 0)

theorem headDev_eq_zero_iff {M : ℕ} (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField)
    (p w j : ℕ) : headDev L p w j = 0 ↔
      Operators.blk (projOp M L jtSeries) (j * p) (j * p) (w + 1) -
          Operators.blk (projOp M L jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          ((Operators.blk (projOp M L jtSeries) (j * p) (j * p) (w + 1) -
            Operators.blk (projOp M L jtSeries) 0 0 (w + 1)) 0) := by
  unfold headDev; exact sub_eq_zero

/-- `X_1 = 0` is the hypothesis `hX` of the admission test, when the initial block has zero first
row. -/
theorem headDev_one_zero_iff {M : ℕ} (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField)
    (p w : ℕ) (hA : ∀ j, Operators.blk (projOp M L jtSeries) 0 0 (w + 1) 0 j = 0) :
    headDev L p w 1 = 0 ↔
      Operators.blk (projOp M L jtSeries) (1 * p) (1 * p) (w + 1) -
          Operators.blk (projOp M L jtSeries) 0 0 (w + 1) =
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (Operators.blk (projOp M L jtSeries) (1 * p) (1 * p) (w + 1) 0) := by
  rw [headDev_eq_zero_iff]
  have : (Operators.blk (projOp M L jtSeries) (1 * p) (1 * p) (w + 1) -
      Operators.blk (projOp M L jtSeries) 0 0 (w + 1)) 0 =
      Operators.blk (projOp M L jtSeries) (1 * p) (1 * p) (w + 1) 0 := by
    ext j; simp [hA j]
  rw [this]

/-- **The dichotomy of the free first heads from the vanishing at the start index.** -/
theorem headDev_dichotomy {M : ℕ} (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField)
    (p w : ℕ) {a : ℕ} (ha : 2 ≤ a) (hXa : headDev L p w a = 0) :
    headDev L p w 1 = 0 ∨ ∃ k, 2 ≤ k ∧ k ≤ a ∧ headDev L p w k = 0 ∧
      ∀ j, 1 ≤ j → j < k → headDev L p w j ≠ 0 :=
  exists_first_stop (fun j => headDev L p w j) ha hXa

/-- **`X_1 = 0` at the first internal head of the `N = 20` mate.** -/
theorem pairMate_headDev_one :
    headDev (Prof.properPaddedInverse pairMate) 3 2 1 = 0 := by
  have hwm : 0 + (2 + 1) ≤ Prof.span pairMate + 1 := by rw [pairMate_span]; norm_num
  have hA := proj_blk_first_row_zero (w := 2)
    (Prof.isPaddedInverse_properPaddedInverse pairMate) (Prof.properPadded_zero_notMem pairMate)
    hwm pairG_boardCuts.1
  exact (headDev_one_zero_iff _ 3 2 hA).2 pairMate_x1_zero

theorem coeffVec_one_eq_e0 (w : ℕ) : coeffVec w (1 : LambdaField⟦X⟧) = e0 w := by
  ext i
  simp only [coeffVec_apply, e0, Pi.single_apply, coeff_one]
  by_cases h : i = 0 <;> simp [h]

/-- **`X_a = 0` at the start of a cell from `eq:cell-blocks`**: the first conjunct of
`CellBlocksEq` is `B_a^+ = A_+ + e r_+`.

[unwitnessed] no instance supplies the `CellBlocksEq` hypothesis at a pair (see
`pairMate_cellBlocks`).  Nothing consumes this theorem: `X_2 = 0` at the pair is
`pairMate_headDev_two`, through `CellRead.first_head_block`. -/
theorem headDev_zero_of_cellBlocks {M p w a : ℕ}
    (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField)
    {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W)
    {Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {ℓ : Fin (w + 1) → LambdaField}
    {b : ℤˣ → Fin (w + 1) → LambdaField} (h : CellBlocksEq E Ba Ba1 ℓ b)
    (hA : E.A 1 = Operators.blk (projOp M L jtSeries) 0 0 (w + 1))
    (hB : Ba 1 = Operators.blk (projOp M L jtSeries) (a * p) (a * p) (w + 1)) :
    headDev L p w a = 0 := by
  have h1 := (h 1).1
  rw [hB, hA] at h1
  have hD : Operators.blk (projOp M L jtSeries) (a * p) (a * p) (w + 1) -
      Operators.blk (projOp M L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (e0 w) (readRow (gram w W) ℓ b 1) := by
    rw [h1]; abel
  unfold headDev
  rw [hD, coeffVec_one_eq_e0]
  have : (Matrix.vecMulVec (e0 w) (readRow (gram w W) ℓ b 1)) 0 = readRow (gram w W) ℓ b 1 := by
    ext j; simp [Matrix.vecMulVec, e0]
  rw [this]; exact sub_self _

end SkewRestorationClock.Cell
