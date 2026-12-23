/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/MateHeads.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceHeads

/-!
# The head sum of the first border of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "On the shifted head the near parent contributes `-B_1^σ u`
and the opposite cell contributes `-T_{-σ} u`."

The mate border `B₂` has the parent board on the left and the turn of the child board `LY` of the
first cell on the right.  Its head sum is `B_1^+ + blk (projOp (antiT LY)) p`, and the second term
is the adjoint of the initial head of the child (`child_turn_head`).  The initial head of the mate
is `E.A 1`, and `E.T (-1)` is its adjoint (`EndHeads.turn`).  Hence `hmate` for `σ = 1` holds, as an
identity of matrices, as soon as the initial head of the mate board is that of the child board:
`initial_head_eq_of_window`: the two heads agree when the first `w + 1`-windows of the two boards
have the same local block (the first windows of the mate and of the cell agree, `lem:windows`),
both boards have the cut at `w + 1`, and their multipliers agree through degree `w`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Grid Matrix PowerSeries

/-- **The initial heads of two boards with the same first window agree.** -/
theorem initial_head_eq_of_window {m s w : ℕ} {H : LambdaField⟦X⟧}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (hwm : w + 1 ≤ m + 1)
    (hws : w + 1 ≤ s + 1) (hb : Operators.blk L 0 0 (w + 1) = Operators.blk LY 0 0 (w + 1))
    (hc : IsCut L (0 + (w + 1))) (hd : IsCut LY (0 + (w + 1)))
    (hU : ∀ n, n ≤ w → coeff n (unitU m L H) = coeff n (unitU s LY H))
    (hU0 : constantCoeff (unitU m L H) ≠ 0) (hV0 : constantCoeff (unitU s LY H) ≠ 0) :
    Operators.blk (projOp m L H) 0 0 (w + 1) = Operators.blk (projOp s LY H) 0 0 (w + 1) := by
  have e1 := blk_projOpOf_local L H (unitU m L H) (a := 0) (w := w) (by omega)
    (fun _ _ hk _ => absurd hk (Nat.not_lt_zero _)) hc (unitU s LY H) hU hU0
  have e2 := blk_projOpOf_local LY H (unitU s LY H) (a := 0) (w := w) (by omega)
    (fun _ _ hk _ => absurd hk (Nat.not_lt_zero _)) hd (unitU s LY H) (fun _ _ => rfl) hV0
  unfold projOp
  rw [e1, e2, hb]

/-- **`hmate` for the first border of the mate, `σ = 1`.**  The head sum of the mate border is
`B_1^+ + E.T (-1)`, as an identity of matrices, when the initial head of the mate board is the
initial head of the child board (`hA`, from `initial_head_eq_of_window`). -/
theorem hmate_first {w m m' t₁ s p : ℕ} {W : LambdaField⟦X⟧}
    (E : EndHeads LambdaField w W) (B : BorderHeads jtSeries m (m' + 1) t₁ s)
    (hpt : p + w ≤ t₁) (hps : p + w ≤ s) (hs : p + w = s)
    {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY : Finset (Fin (s + 1))}
    (hY : IsPaddedInverse (mulMat s jtSeries) LY CY IY) (h0 : (0 : Fin (s + 1)) ∉ CY)
    (hl : Fin.last s ∉ IY) (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p) (hBY : B.Y = antiT LY)
    (hgram : ∀ i, i ≤ w → coeff i (boardW s LY jtSeries) = coeff i W)
    (hEA1 : E.A 1 = Operators.blk (projOp m' B.L jtSeries) 0 0 (w + 1))
    (hA : Operators.blk (projOp m' B.L jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp s LY jtSeries) 0 0 (w + 1))
    (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hB1 : B1 1 = Operators.blk (projOp m' B.L jtSeries) p p (w + 1)) :
    B.headSum p w hpt hps = B1 1 + E.T (-1) := by
  have hT : E.T (-1) = adj (gram w W) (E.A 1) := by
    have := E.turn (-1)
    rwa [neg_neg] at this
  rw [headSum_eq, hBY, child_turn_head hs hY h0 hl c1 c2, gram_congr hgram, hT, hEA1, hA, hB1]

end SkewRestorationClock.Cell
