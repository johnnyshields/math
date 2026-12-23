/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinEnterSpanning.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.ThinEnter

/-!
# The deviation of `lem:enter` vanishes at a spanning head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`, `lem:enter`).

`enterDeviationLower_of_spanning`: when the head `B_s = blk (projOp m LH jtSeries) s s (w + 1)` and
the initial head `B_0` differ by a rank-one matrix `e ⊗ (row 0 of B_s)` (the conclusion of
`lem:span-head`), the deviation `Y` of `lem:enter` is zero, so `EnterDeviationLower` holds at `s`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

/-- **`EnterDeviationLower` at a head that differs from the initial one by `e ⊗ (row 0)`.** -/
theorem enterDeviationLower_of_spanning {m w s : ℕ}
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (h : blk (projOp m LH jtSeries) s s (w + 1) - blk (projOp m LH jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m LH jtSeries) s s (w + 1) 0)) :
    EnterDeviationLower (m := m) (w := w) (s := s) LH := by
  intro Y _ hY i j _
  rw [h] at hY
  have h0 : (1 : LambdaField) • Y = 0 := by
    have := hY
    exact (add_eq_left.mp this.symm)
  have : Y = 0 := by simpa using h0
  rw [this]; rfl

end SkewRestorationClock.Ribbon
