/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.SourceCompositeCell
import SkewRestorationClock.Cell.CopyCuts

/-!
# The terminal head of the turned read of a cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

`hT_window_turn` is the turned analog of `Window.hT_window`: in the turned read of a cell `[g, y]`
the terminal head `E.T (-1)` is the head block at `p` of the projection of the turn of the child
board `LY`.  The cut of the turned cell inverse at `y.rev + p` comes from the cut of `LY` at
`w + 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid SkewRestorationClock.Strip
  SkewRestorationClock.Domino Matrix PowerSeries

/-- **`hT` of the turned read.**  `R` is a read of the cell `[g, y]`; `hT'` identifies the terminal
head of `E` in the turned read with the proper block of the cell; `LY` is the child board of the
cell, with the cut at `w + 1`. -/
theorem hT_window_turn {m : ℕ} [NeZero (m + 1)] {H : LambdaField⟦X⟧}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    {g y : Fin (m + 1)} {p w : ℕ} {W : LambdaField⟦X⟧} (R : CellRead H L C I g y p w W)
    (E : EndHeads LambdaField w W) (hs2' : (y.rev : ℕ) + p + w < m + 1)
    (hT' : E.T (-1) = blk (properP H (antiT L) y.rev g.rev) ((y.rev : ℕ) + p) hs2')
    {LY : Matrix (Fin (p + w + 1)) (Fin (p + w + 1)) LambdaField}
    (hLY : ∀ x z : Fin (p + w + 1), LY x z =
      compInv L g y ⟨g + x, by have := y.2; have := R.hy; have := x.2; omega⟩
        ⟨g + z, by have := y.2; have := R.hy; have := z.2; omega⟩)
    (hc : IsCut LY (w + 1)) :
    E.T (-1) = Operators.blk (projOp (p + w) (antiT LY) H) p p (w + 1) := by
  have hy := R.hy
  have hyn := y.2
  have hgn := g.2
  have hLY' : ∀ x z : Fin (p + w + 1), antiT LY x z =
      compInv (antiT L) y.rev g.rev ⟨y.rev + x, by have := x.2; simp only [Fin.val_rev]; omega⟩
        ⟨y.rev + z, by have := z.2; simp only [Fin.val_rev]; omega⟩ := by
    intro x z
    rw [antiT_apply, hLY, compInv_antiT]
    congr 1 <;> exact Fin.ext (by have := x.2; have := z.2; simp only [Fin.val_rev]; omega)
  have hcut : IsCut (antiT LY) p :=
    isCut_antiT_of LY (by rw [show p + w + 1 - p = w + 1 by omega]; exact hc)
  have hcutT := hcut_of_child_cut (R.turn).hy hLY' hcut
  exact endT_turn_of_cellRead R E hs2' hT' hcutT hLY

end SkewRestorationClock.Cell
