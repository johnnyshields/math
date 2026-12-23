/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopCorner.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopLargest

/-!
# Terminal clipping: the corner of the terminal head vanishes

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`): "Its first row is zero since the two corners vanish by nonspanning and terminal
clipping."

The last position is not a selected row of a proper board, so the last column of the board, and
hence of its projection, is zero (`projOp_last_col_zero`); the corner `(0, w)` of the block at `b`,
`b + w = m`, is the entry in the last column (`terminal_corner_zero`), in the plain read and, the
last position being the position `0` of the turned board, in the turned read
(`terminal_corner_zero_turn`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem projOp_last_col_zero {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I)
    (hlast : Fin.last m ∉ I) (b : Fin (m + 1)) : projOp m L jtSeries b (Fin.last m) = 0 := by
  rw [projOp_eq, Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  have h : (L * mulMat m (valueV m L jtSeries)) a (Fin.last m) = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c = Fin.last m
    · subst hc
      rw [hL.col_eq_zero a _ hlast, zero_mul]
    · rw [mulMat_apply, if_neg (by
        intro hh
        apply hc
        exact Fin.ext (le_antisymm (Nat.lt_succ_iff.mp c.2) hh)), mul_zero]
  rw [h, mul_zero]

/-- **Terminal clipping**: the corner of the terminal head vanishes. -/
theorem terminal_corner_zero {m w b : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I)
    (hlast : Fin.last m ∉ I) (hb : b + w = m) :
    Operators.blk (projOp m L jtSeries) b b (w + 1) 0 (Fin.last w) = 0 := by
  have hk : b + ((0 : Fin (w + 1)) : ℕ) < m + 1 := by simp; omega
  have hl : b + ((Fin.last w : Fin (w + 1)) : ℕ) < m + 1 := by simp [Fin.val_last]; omega
  simp only [Operators.blk, Matrix.of_apply, Operators.ext]
  rw [dif_pos ⟨hk, hl⟩]
  have e : (⟨b + ((Fin.last w : Fin (w + 1)) : ℕ), hl⟩ : Fin (m + 1)) = Fin.last m :=
    Fin.ext (by simp [Fin.val_last]; omega)
  rw [e]
  exact projOp_last_col_zero hL hlast _

/-- The terminal corner in the turned read. -/
theorem terminal_corner_zero_turn {m w b : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m (jtSeries : LambdaField⟦X⟧)) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hb : b + w = m) :
    Operators.blk (projOp m (antiT L) jtSeries) b b (w + 1) 0 (Fin.last w) = 0 := by
  have hL' := Windows.isPaddedInverse_antiT (H := (jtSeries : LambdaField⟦X⟧)) hL
  refine terminal_corner_zero hL' ?_ hb
  intro h
  rw [Finset.mem_map_equiv] at h
  exact h0 (by simpa [Fin.revPerm] using h)

end SkewRestorationClock.Cell
