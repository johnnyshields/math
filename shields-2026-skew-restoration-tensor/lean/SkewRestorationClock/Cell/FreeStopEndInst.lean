/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopEndInst.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopEnd
import SkewRestorationClock.Cell.FreeStopAdmitInst
import SkewRestorationClock.Cell.B20E

/-!
# The end heads of the `N = 20`b mate from the board data

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): the end heads built from the board data of `lem:enter` (`endHeadsOfData`) are those
built from the first child board of the mate (`b20E`).

`b20_endHeadsOfData`: for the board data `D` of the pair at the window `3` with `D.LH = b20LH`, the paired
end equality of the mate blocks at `0` and `18` follows from that of the cell, and the four end heads
of `endHeadsOfData D` equal those of `b20E K`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino SkewRestorationClock.Grid
  SkewRestorationClock.Compensation PowerSeries Matrix

/-- **The end heads of the mate from the board data are those of the cell** at the `N = 20`b pair. -/
theorem b20_endHeadsOfData (D : EnterBoardData (Prof.span b20Partner) 2 3)
    (hLH : D.LH = b20LH b20Mate_span_eq) {O₂ : ProfileOcc b20Mate pairF 5}
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY) :
    ∃ hp, (∀ σ, (endHeadsOfData D (b := 18) hp).A σ = (b20E K (b20_hpaired hK)).A σ) ∧
      ∀ σ, (endHeadsOfData D (b := 18) hp).T σ = (b20E K (b20_hpaired hK)).T σ := by
  have hm := b20Mate_span_eq
  have e : ∀ a l, Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) a a l =
      Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate) jtSeries)
        a a l := by
    intro a l; rw [hLH]; exact blk_projOp_cast b20Mate hm a l
  have hb : boardW (Prof.span b20Partner) D.LH jtSeries = b20W := by
    rw [hLH]; exact boardW_castBoard b20Mate hm
  have hA : Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 0 0 (2 + 1) = cellN0 K := by
    rw [e]; exact (b20G_window_heads O₂ O₂.r_pos hK).1
  have hT : Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 18 18 (2 + 1) = cellNp K := by
    rw [e]; exact b20G_T_plus O₂ O₂.r_pos hK
  have hp : ∀ x, rhoRow 2 (boardW (Prof.span b20Partner) D.LH jtSeries) ⬝ᵥ x = 0 →
      InKe 2 (((Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 0 0 (2 + 1) -
          Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 18 18 (2 + 1)) -
        adj (gram 2 (boardW (Prof.span b20Partner) D.LH jtSeries))
          (Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 0 0 (2 + 1) -
            Operators.blk (projOp (Prof.span b20Partner) D.LH jtSeries) 18 18 (2 + 1))) *ᵥ x) := by
    rw [hA, hT, hb]; exact b20_hpaired hK
  refine ⟨hp, fun σ => ?_, fun σ => ?_⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [endHeadsOfData_A_plus]; simp [b20E, hA]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [endHeadsOfData, endHeadsOfCell, b20E, hne, hT, hb]
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · rw [endHeadsOfData_T_plus]; simp [b20E, hT]
    · have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simp [endHeadsOfData, endHeadsOfCell, b20E, hne, hA, hb]

end SkewRestorationClock.Cell
