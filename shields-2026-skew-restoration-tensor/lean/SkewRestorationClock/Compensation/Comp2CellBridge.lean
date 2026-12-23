/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CellBridge.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2HeadDev
import SkewRestorationClock.Cell.CopyHeadAction

/-!
# The blocks of `eq:cell-blocks` are the blocks of `projOp`

`lem:cell-blocks`, `eq:cell-blocks`: `Cell.cell_blocks_pair` states the heads of a cell read through
`Cell.blk (bigP H L) s` (matrices indexed by `Fin n`), while the deviations `headDev` and the
operators of `lem:enter` use `Operators.blk (projOp m L H) s s (w + 1)`.

* `cellBlk_eq_blk`: the two principal blocks of a matrix agree.
* `cellBlk_bigP_eq_blk_projOp`: `Cell.blk (bigP H L) s = Operators.blk (projOp m L H) s s (w + 1)`
  for a board of span `m`.
* `headDev_zero_of_cellBlocks'`: `headDev_zero_of_cellBlocks` with the heads of the start formula
  given as `Cell.blk (bigP ..)` blocks.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators Matrix PowerSeries

theorem cellBlk_eq_blk {m w s : ℕ} (P : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (hs : s + w < m + 1) :
    Cell.blk (w := w) P s hs = Operators.blk P s s (w + 1) := by
  ext i j
  simp only [Cell.blk, Matrix.of_apply, Operators.blk, Operators.ext]
  rw [dif_pos ⟨by have := i.2; omega, by have := j.2; omega⟩]

theorem cellBlk_bigP_eq_blk_projOp {m w s : ℕ} (H : LambdaField⟦X⟧)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (hs : s + w < m + 1) :
    Cell.blk (w := w) (bigP H L) s hs = Operators.blk (projOp m L H) s s (w + 1) := by
  rw [bigP_eq_projOp, cellBlk_eq_blk]

/-- **`X_a = 0` at the start of a cell**, with the heads of `eq:cell-blocks` given as
`Cell.blk (bigP ..)` blocks.

[unwitnessed] no instance supplies the `CellBlocksEq` hypothesis at a pair (see
`pairMate_cellBlocks`).  Nothing consumes this theorem. -/
theorem headDev_zero_of_cellBlocks' {M p w a : ℕ}
    (L : Matrix (Fin (M + 1)) (Fin (M + 1)) LambdaField) (H : LambdaField⟦X⟧)
    {W : LambdaField⟦X⟧} (E : EndHeads LambdaField w W)
    {Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {ℓ : Fin (w + 1) → LambdaField}
    {b : ℤˣ → Fin (w + 1) → LambdaField} (h : CellBlocksEq E Ba Ba1 ℓ b)
    (hs0 : 0 + w < M + 1) (hsa : a * p + w < M + 1)
    (hA : E.A 1 = Cell.blk (w := w) (bigP H L) 0 hs0)
    (hB : Ba 1 = Cell.blk (w := w) (bigP H L) (a * p) hsa) (hH : H = jtSeries) :
    headDev L p w a = 0 := by
  subst hH
  exact headDev_zero_of_cellBlocks L E h (by rw [hA, cellBlk_bigP_eq_blk_projOp])
    (by rw [hB, cellBlk_bigP_eq_blk_projOp])

end SkewRestorationClock.Cell
