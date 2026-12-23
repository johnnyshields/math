/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2Chart.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2Boards
import SkewRestorationClock.Operators.UniqueEndGauge

/-!
# The row test from a cut board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:last-column`): "Undo the common lower triangular gauges of the two actual
weak squares."

For the padded inverse `L` of the proper square of a mate board (`0 ∉ C`) with cuts at the ends of
the window `[a, a + w]`, the head block of the projection is `M_{1/U} L_head M_V` with
`L_head = HeadBoard.ofWindow` and the series `U`, `V` of the whole board (`projOp_head`), both of
constant term `1`.  A native reference with the actual low gauges is `M_{1/U} L' M_V` for a head
board `L'`.  Then the deviation `X_i = B_i^+ - A` at a doubly nonspanning pair has the row test
(`firstRowReach_of_chart`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

/-- **The row test for a deviation read off a cut board.**  `S.Bp i` is the head block at the window
`a` of the projection of the board `L`, and the reference `S.A` is a native head board `H'` under the
gauges of the same board. -/
theorem firstRowReach_of_chart {w m : ℕ} {W : LambdaField⟦X⟧} {M : ℕ} (S : HeadSplit w W M)
    (i : ℕ) (hlam : S.lamP i = 0) {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) {a : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (H' : HeadBoard w)
    (hBp : S.Bp i = blk (projOp m L jtSeries) a a (w + 1))
    (hA : S.A = mulMat w (unitU m L jtSeries)⁻¹ * H'.L * mulMat w (valueV m L jtSeries)) :
    FirstRowReach (S.X i) := by
  have hga : constantCoeff (unitU m L jtSeries)⁻¹ ≠ 0 := by
    rw [gauge_inv_const hL h0]; exact one_ne_zero
  have hgb : constantCoeff (valueV m L jtSeries) ≠ 0 := by
    rw [valueV_const hL h0]; exact one_ne_zero
  exact firstRowReach_of_boards S i hlam (HeadBoard.ofWindow he hweak hL hw hc1 hc2) H' hga hgb
    (by rw [hBp]; exact projOp_head he hweak hL h0 hw hc1 hc2) hA

end SkewRestorationClock.Compensation
