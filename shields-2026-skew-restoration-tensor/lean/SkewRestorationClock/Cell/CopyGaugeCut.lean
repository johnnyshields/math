/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyGaugeCut.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyGaugeBlock
import SkewRestorationClock.Cell.CellDot
import SkewRestorationClock.Cell.CopyPair

/-!
# The gauges agree for a cell with the cut at `g + p`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal
head» (`lem:cell-blocks`): the cuts of `K` give `H_K(p - 1) = 1`, so the proper cell inverse has
the cut at `g + p`.

`CellRead.terminal_block_eq_of_cut`: with `compInv L g y x z = 0` for `x < g + p ≤ z`, the terminal
block of `properP` (board gauge) equals that of `pCell` (cell gauge), as matrices
(`properP_block_eq_intrinsic`).  `cell_blocks_pair_cut`: then `E.T` of `cell_blocks_pair` is the
terminal block of the cell-gauge projection, the projection of the child board.  The two
`d * cross` terms of `CopyGaugeBlock` vanish under the cut.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino Matrix Finset PowerSeries

variable {K : Type*} [Field K] {m : ℕ} [NeZero (m + 1)] {H : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}
  {p w : ℕ} {W : K⟦X⟧}

/-- The terminal block of the cell-gauge projection acts as the projection on the window vector. -/
theorem pCell_block_mulVec (u : Fin (w + 1) → K) (hs : (g : ℕ) + p + w < m + 1) (i : Fin (w + 1)) :
    (blk (pCell H L g y) ((g : ℕ) + p) hs *ᵥ u) i =
      (pCell H L g y *ᵥ phiVec (X ^ p * ofVec w u) g) ⟨g + (p + i), by have := i.2; omega⟩ := by
  have := mulVec_window (s := (g : ℕ) + p) hs (pCell H L g y) (phiVec (X ^ p * ofVec w u) g) u
    (fun z => by rw [phiVec_apply]) i
  rw [← this]
  congr 1
  exact Fin.ext (by simp only; omega)

/-- **With the cut at `g + p` the two gauges give the same terminal block.** -/
theorem CellRead.terminal_block_eq_of_cut (R : CellRead H L C I g y p w W)
    (hcut : ∀ x z : Fin (m + 1), (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0)
    (hs : (g : ℕ) + p + w < m + 1) :
    blk (properP H L g y) ((g : ℕ) + p) hs = blk (pCell H L g y) ((g : ℕ) + p) hs := by
  have hvec : ∀ u : Fin (w + 1) → K,
      blk (properP H L g y) ((g : ℕ) + p) hs *ᵥ u = blk (pCell H L g y) ((g : ℕ) + p) hs *ᵥ u := by
    intro u
    funext i
    rw [pCell_block_mulVec u hs i, ← properP_block_eq_intrinsic R u hcut hs i]
    rfl
  ext i j
  have := congrFun (hvec (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

/-- **`eq:cell-blocks` with `E.T` in the cell gauge.**  Under the cut, the terminal head of
`cell_blocks_pair` is the terminal block of the projection of the child board. -/
theorem cell_blocks_pair_cut (R : CellRead H L C I g y p w W) (E : EndHeads K w W)
    (hcut : ∀ x z : Fin (m + 1), (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0)
    (hs2 : (g : ℕ) + p + w < m + 1)
    (hT : E.T 1 = blk (properP H L g y) ((g : ℕ) + p) hs2) :
    E.T 1 = blk (pCell H L g y) ((g : ℕ) + p) hs2 := by
  rw [hT]; exact R.terminal_block_eq_of_cut hcut hs2

end SkewRestorationClock.Cell
