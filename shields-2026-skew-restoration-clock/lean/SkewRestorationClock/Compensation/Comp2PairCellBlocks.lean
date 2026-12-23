/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairHA

/-!
# `eq:cell-blocks` at the `N = 20` mate

`lem:cell-blocks`, `eq:cell-blocks`: for the `CellRead` `pairMate_cellRead` of the cell `[6, 11]`
and end heads `E` of the mate, `Cell.cell_blocks_pair` gives `CellBlocksEq`:
`B_a^σ = A_σ + e r_σ`, `B_{a+1}^σ = T_σ + b_σ ρ` for both reads.  Its hypotheses are the four window
identifications of the end heads with the proper heads of the cell at `g` and `g + p`, in the read
and in its turn.  The initial head `A_+` of the read is identified here (`pairMate_hA_of`); the
other three are the inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words Matrix PowerSeries

/-- **The initial head `A_+` is the proper head of the cell at `g = 6`**, when `E.A 1` is the
initial block of `projOp`. -/
theorem pairMate_hA_of {W : LambdaField⟦X⟧} (E : EndHeads LambdaField 2 W)
    (h : E.A 1 = Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
      jtSeries) 0 0 (2 + 1)) :
    E.A 1 = Cell.blk (w := 2) (properP jtSeries (Prof.properPaddedInverse pairMate) cellG cellY)
      (cellG : ℕ) (by simp [cellG, pairMate_span]) := by
  rw [h]
  exact (pairMate_properP_head_eq_A (by rw [pairMate_span]; norm_num)).symm

/-- **`eq:cell-blocks` at the mate** for end heads `E` with the window identifications `hA`, `hT`,
`hA'`, `hT'`.

[unwitnessed] the four identifications are inputs and `hT`, `hA'`, `hT'` are not proved, so no
instance exists.  The end heads `pairE K (pair_hpaired hK)` of the child board `K` exist
(`pair_hpaired` is proved at the `N = 20` pair); their `A 1` is the initial head of the proper
board (`pairG_window_heads`), so `hA` follows from `pairMate_hA_of`; `hT`, `hA'`, `hT'` need the
proper heads of the cell at `g + p` in both reads to equal `T_±`, which holds numerically and is not
proved.  Nothing consumes this theorem (`pair_freeFirst_final` identifies the end heads with the
heads of the mate board directly). -/
theorem pairMate_cellBlocks
    (E : EndHeads LambdaField 2 (jtSeries * uSer jtSeries (Prof.properPaddedInverse pairMate) *
      uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))))
    (hs1 : (cellG : ℕ) + 2 < Prof.span pairMate + 1)
    (hs2 : (cellG : ℕ) + 3 + 2 < Prof.span pairMate + 1)
    (hs1' : (cellY.rev : ℕ) + 2 < Prof.span pairMate + 1)
    (hs2' : (cellY.rev : ℕ) + 3 + 2 < Prof.span pairMate + 1)
    (hA : E.A 1 = Cell.blk (w := 2)
      (properP jtSeries (Prof.properPaddedInverse pairMate) cellG cellY) cellG hs1)
    (hT : E.T 1 = Cell.blk (w := 2)
      (properP jtSeries (Prof.properPaddedInverse pairMate) cellG cellY) (cellG + 3) hs2)
    (hA' : E.A (-1) = Cell.blk (w := 2)
      (properP jtSeries (antiT (Prof.properPaddedInverse pairMate)) cellY.rev cellG.rev)
      cellY.rev hs1')
    (hT' : E.T (-1) = Cell.blk (w := 2)
      (properP jtSeries (antiT (Prof.properPaddedInverse pairMate)) cellY.rev cellG.rev)
      (cellY.rev + 3) hs2') :
    ∃ Ba Ba1 : ℤˣ → Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField,
      CellBlocksEq E Ba Ba1 (lVec (Prof.properPaddedInverse pairMate) cellG cellY
          (jtSeries * uSer jtSeries (Prof.properPaddedInverse pairMate) *
            uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) 3 2)
        (fun σ => if σ = 1 then bVec jtSeries (Prof.properPaddedInverse pairMate) cellG cellY 3 2
          else bVec jtSeries (antiT (Prof.properPaddedInverse pairMate)) cellY.rev cellG.rev 3 2) ∧
      Ba 1 = Cell.blk (w := 2) (bigP jtSeries (Prof.properPaddedInverse pairMate)) cellG hs1 :=
  by
  obtain ⟨Ba, Ba1, h, h1, -⟩ := cell_blocks_pair pairMate_cellRead E hs1 hs2 hs1' hs2' hA hT hA' hT'
  exact ⟨Ba, Ba1, h, h1⟩

end SkewRestorationClock.Cell
