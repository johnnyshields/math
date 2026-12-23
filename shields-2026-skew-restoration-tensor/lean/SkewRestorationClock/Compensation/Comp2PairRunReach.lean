/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairRunReach.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairRunDev
import SkewRestorationClock.Compensation.Comp2Chart

/-!
# The row test for the deviations of a run, when the reference has corner zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:last-column`: "Undo the common lower triangular gauges of the two actual weak squares").

`hreach_of_corner_zero`: for a board `LH` with a weak sorted pairing of its selection, cuts at the windows
`s₀ p` and `l p`, and the corner of the block at `s₀ p` zero (so that the reference `A = P_{s₀} - c E_0` of
`run_native_on_boards` has `c = 0` and is the actual block), the matrix `P_l - P_{s₀} + c E_0` has the row
test: it is the difference of two heads under the common gauges (`projOp_head`,
`firstRowReach_headBoards`, `firstRowReach_gauged`).

When the corner at `s₀ p` is nonzero (a spanning stop, `c ≠ 0`) the reference `P - c E_0` is not a head
block, and the first row of the difference is not controlled by the gauged comparison of two boards.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem hreach_of_corner_zero {m w : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C) {a b : ℕ}
    (hwa : a + (w + 1) ≤ m + 1) (hwb : b + (w + 1) ≤ m + 1)
    (ca1 : IsCut L a) (ca2 : IsCut L (a + (w + 1)))
    (cb1 : IsCut L b) (cb2 : IsCut L (b + (w + 1)))
    (W : LambdaField⟦X⟧) (c : LambdaField) (hc : c = 0) :
    FirstRowReach (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) b b (w + 1) +
      c • E0 w W) := by
  subst hc
  rw [zero_smul, add_zero, projOp_head he hweak hL h0 hwa ca1 ca2,
    projOp_head he hweak hL h0 hwb cb1 cb2, ← Matrix.sub_mul, ← Matrix.mul_sub]
  have hga : constantCoeff (unitU m L jtSeries)⁻¹ ≠ 0 := by
    rw [gauge_inv_const hL h0]; exact one_ne_zero
  have hgb : constantCoeff (valueV m L jtSeries) ≠ 0 := by
    rw [valueV_const hL h0]; exact one_ne_zero
  exact firstRowReach_gauged hga hgb _ (firstRowReach_headBoards _ _)

end SkewRestorationClock.Compensation
