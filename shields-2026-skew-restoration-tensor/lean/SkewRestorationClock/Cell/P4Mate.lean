/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/P4Mate.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.P4Free
import SkewRestorationClock.Cell.P4MateGram
import SkewRestorationClock.Cell.MateHeads

/-!
# The mate side of the `p = 4`, `w = 1` pair, read `σ = 1`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`p4_hmate_one`: the head sum of the first mate border is `B_1^+` plus `E.T (-1)` on `R_0`, from
`hmate_first` with the first-window facts of `p4G_terminal`; the identifications of the mate
(`hEA1`, `hB1`, `hgramM`) are named inputs.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- **`Hmate` at the `p = 4` pair, read `σ = 1`.** -/
theorem p4_hmate_one {f : Lambda} (O₂ : ProfileOcc p4Src f 5) {W : LambdaField⟦X⟧}
    (E : EndHeads LambdaField 1 W) (B1 : ℤˣ → Matrix (Fin (1 + 1)) (Fin (1 + 1)) LambdaField)
    (hEA1 : E.A 1 = Operators.blk
      (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) 0 0 (1 + 1))
    (hB1 : B1 1 = Operators.blk
      (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) 4 4 (1 + 1))
    (hgramM : ∀ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
      (CY IY : Finset (Fin (5 + 1))), IsChildBoard O₂.mate 0 LY CY IY →
      ∀ i, i ≤ 1 → coeff i (boardW 5 LY jtSeries) = coeff i W) :
    ∀ (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span p4Src + 1) (O₂.a 1 - 1) 5)
      (hpt : 4 + 1 ≤ O₂.a 1 - 1) (hps : 4 + 1 ≤ 5), B₂.L = Prof.properPaddedInverse p4Src →
      (∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow 1 W ⬝ᵥ x = 0 →
        B₂.headSum 4 1 hpt hps *ᵥ x = B1 1 *ᵥ x + E.T (-1) *ᵥ x := by
  intro B₂ hpt hps hBL ⟨LY, CY, IY, hch, hBY⟩ x _
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hch
  have key := hmate_first E B₂ hpt hps rfl hch.1 h0Y hlY (p4G_childCut2 O₂ O₂.r_pos hch)
    (p4G_childCut4 O₂ O₂.r_pos hch) hBY (hgramM LY CY IY hch)
    (by rw [hBL]; exact hEA1) (by rw [hBL]; exact (p4G_terminal O₂ O₂.r_pos hch).1)
    B1 (by rw [hBL]; exact hB1)
  rw [key, Matrix.add_mulVec]

end SkewRestorationClock.Cell
