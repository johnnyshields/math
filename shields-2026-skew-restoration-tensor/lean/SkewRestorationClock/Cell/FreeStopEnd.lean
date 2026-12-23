/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopEnd.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopTurn
import SkewRestorationClock.Cell.AdmissionEnd
import SkewRestorationClock.Operators.StarDuality

/-!
# The end heads of the mate from the board data of `lem:enter`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "Write `A_σ, T_σ` for the initial and terminal proper head projections of the
mate."

`endHeadsOfData`: for the board data `D` of `lem:enter` with the terminal window `b` (`b + w = m`,
cut at `b`), the end heads `A_+ = B^+_0`, `T_+ = B^+_b` of the plus read of the mate, with the paired end
equality `π(Δ_+ + Δ_-)|_{R_0} = 0` as the only hypothesis (`endHeadsOfCell`).  `endHeadsOfData_A_minus`,
`endHeadsOfData_T_minus`: the minus heads are the blocks of the turned board at `0` and at `b`
(`blk_projOp_antiT_adj`), so `E` is the pair of blocks of the two reads at the two end windows.
`endHeads_eq_of_A`: two end-head structures over the same series agree when their initial heads do.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

variable {m w s : ℕ}

/-- **The end heads of the mate from the plus-read blocks at `0` and `b`.** -/
noncomputable def endHeadsOfData (D : EnterBoardData m w s) {b : ℕ}
    (hpaired : ∀ x, rhoRow w (boardW m D.LH jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp m D.LH jtSeries) b b (w + 1)) -
        adj (gram w (boardW m D.LH jtSeries)) (Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp m D.LH jtSeries) b b (w + 1))) *ᵥ x)) :
    EndHeads LambdaField w (boardW m D.LH jtSeries) :=
  endHeadsOfCell (constantCoeff_boardW_ne_zero D.hH D.h0H D.hlastH) _ _ hpaired

theorem endHeadsOfData_A_plus (D : EnterBoardData m w s) {b : ℕ} (hp) :
    (endHeadsOfData D (b := b) hp).A 1 = Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) :=
  endHeadsOfCell_A_plus _ _ _ _

theorem endHeadsOfData_T_plus (D : EnterBoardData m w s) {b : ℕ} (hp) :
    (endHeadsOfData D (b := b) hp).T 1 = Operators.blk (projOp m D.LH jtSeries) b b (w + 1) :=
  endHeadsOfCell_T_plus _ _ _ _

theorem gram_boardW_eq (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    boardW m L jtSeries = jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries := by
  unfold boardW wOf; ring

/-- The minus initial head of the end heads is the block of the turned board at `0`. -/
theorem endHeadsOfData_A_minus (D : EnterBoardData m w s) {b : ℕ} (hb : b + w = m)
    (cb : IsCut D.LH b) (hp) :
    (endHeadsOfData D (b := b) hp).A (-1) =
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hU : constantCoeff (unitU m D.LH jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU D.hH D.h0H]; exact one_ne_zero
  obtain ⟨hL', h0', -⟩ := board_antiT D.hH D.h0H D.hlastH
  have hU' : constantCoeff (unitU m (antiT D.LH) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL' h0']; exact one_ne_zero
  have htop : IsCut D.LH (b + (w + 1)) := by
    have : b + (w + 1) = m + 1 := by omega
    rw [this]; exact isCut_top _
  have k1 : IsCut (antiT D.LH) 0 := isCut_zero _
  have k2 : IsCut (antiT D.LH) (0 + (w + 1)) := by simpa using D.cK0
  have := blk_projOp_antiT_adj (w := w) (m := m) (a := b) (a' := 0) (by omega) cb htop k1 k2 hU hU'
  rw [this, ← gram_boardW_eq]
  simp [endHeadsOfData, endHeadsOfCell, hne]

/-- The minus terminal head of the end heads is the block of the turned board at `b`. -/
theorem endHeadsOfData_T_minus (D : EnterBoardData m w s) {b : ℕ} (hb : b + w = m) (hp) :
    (endHeadsOfData D (b := b) hp).T (-1) =
      Operators.blk (projOp m (antiT D.LH) jtSeries) b b (w + 1) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hU : constantCoeff (unitU m D.LH jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU D.hH D.h0H]; exact one_ne_zero
  obtain ⟨hL', h0', -⟩ := board_antiT D.hH D.h0H D.hlastH
  have hU' : constantCoeff (unitU m (antiT D.LH) jtSeries) ≠ 0 := by
    rw [Domino.constantCoeff_unitU hL' h0']; exact one_ne_zero
  have k1 : IsCut (antiT D.LH) b := isCut_antiT_of D.LH (by
    have : m + 1 - b = 0 + (w + 1) := by omega
    rw [this]; simpa using D.cH0)
  have k2 : IsCut (antiT D.LH) (b + (w + 1)) := isCut_antiT_of D.LH (by
    have : m + 1 - (b + (w + 1)) = 0 := by omega
    rw [this]; exact isCut_zero _)
  have := blk_projOp_antiT_adj (w := w) (m := m) (a := 0) (a' := b) (by omega) (isCut_zero _)
    (by simpa using D.cH0) k1 k2 hU hU'
  rw [this, ← gram_boardW_eq]
  simp [endHeadsOfData, endHeadsOfCell, hne]

/-- **Two end-head structures over the same series with the same initial heads are equal.** -/
theorem endHeads_eq_of_A {W : LambdaField⟦X⟧} (E E' : EndHeads LambdaField w W)
    (hA : ∀ σ, E.A σ = E'.A σ) : ∀ σ, E.T σ = E'.T σ := fun σ => by
  rw [E.turn σ, E'.turn σ, hA]

end SkewRestorationClock.Cell
