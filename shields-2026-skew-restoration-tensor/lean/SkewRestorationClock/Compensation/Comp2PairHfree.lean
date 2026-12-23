/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairHfree.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Hfree
import SkewRestorationClock.Cell.FirstHeadTerminal
import SkewRestorationClock.Compensation.Comp2PairFree

/-!
# `eq:free-first` and the terminal inclusions of the first head at the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`) and «Admitting a mark on a single copy» (`prop:admission`).

* `pair_terminal_of_hfree`: the two terminal clauses of `Cell.FirstHeadBetween` at the head `1`
  (`terminal_col_in_head`, `terminal_row_out_head`), from `eq:free-first` on `R_0` for the proper
  board of `pairMate` at the windows `3` and `18` and the cuts at `3`, `6`, `18`.
* `pair_terminal`: the two clauses with `eq:free-first` supplied by `pair_hfree`; no hypothesis.
* `pair_terminal_decided`: the same clauses from the direct finite check.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

theorem pair_cut18 : IsCut (Prof.properPaddedInverse pairMate) 18 := by
  refine isCut_properPadded_generic pairMate (by norm_num) (by rw [pairMate_span]; norm_num) ?_
  have := pairG_height 17 (by norm_num)
  have h18 := pairG_hAt.2.2.2
  show heightB pairMate.cells 17 = 1
  omega

/-- The terminal clauses of `Cell.FirstHeadBetween` at the head `1` of the mate (windows `3` and
`18`, `w = 2`). -/
def PairTerminalClauses : Prop :=
  (∀ i, (hi : i ≤ 2) →
    (⟨18 + i, by rw [pairMate_span]; omega⟩ : Fin (Prof.span pairMate + 1)) ∈
      Finset.univ.image (Prof.properCol pairMate) →
    (⟨3 + i, by rw [pairMate_span]; omega⟩ : Fin (Prof.span pairMate + 1)) ∈
      Finset.univ.image (Prof.properCol pairMate)) ∧
  (∀ i, (hi : i < 2) →
    (⟨18 + i, by rw [pairMate_span]; omega⟩ : Fin (Prof.span pairMate + 1)) ∉
      Finset.univ.image (Prof.properRow pairMate) →
    (⟨3 + i, by rw [pairMate_span]; omega⟩ : Fin (Prof.span pairMate + 1)) ∉
      Finset.univ.image (Prof.properRow pairMate))

/-- **The terminal clauses of `Cell.FirstHeadBetween` at the head `1` of the mate**, from
`eq:free-first` and the cuts of the proper board at `3`, `6`, `18`. -/
theorem pair_terminal_of_hfree
    (hfree : ∀ x, rhoRow 2 pairW ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
          3 3 (2 + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
          18 18 (2 + 1) *ᵥ x) :
    PairTerminalClauses := by
  unfold PairTerminalClauses
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have hL := Prof.isPaddedInverse_properPaddedInverse pairMate
  have h0 := Prof.properPadded_zero_notMem pairMate
  have hlast := Prof.properPadded_last_notMem pairMate
  obtain ⟨c3, -⟩ := pairG_boardCuts
  have c6 : IsCut (Prof.properPaddedInverse pairMate) (3 + (2 + 1)) := pairG_cut6
  refine ⟨fun i hi hb => ?_, fun i hi hb => ?_⟩
  · exact terminal_col_in_head (a := 3) (b := 18) (w := 2) (H := jtSeries) (by omega) hL h0
      hlast (by omega) c3 c6 pair_cut18 hfree hi hb
  · exact terminal_row_out_head (a := 3) (b := 18) (w := 2) (H := jtSeries) (by omega)
      (by rw [constantCoeff_jtSeries]; exact one_ne_zero) hL h0 hlast (by omega) c3 c6
      pair_cut18 hfree hi hb

/-- **The terminal clauses at the pair by the general mechanism**, no hypothesis. -/
theorem pair_terminal : PairTerminalClauses := pair_terminal_of_hfree pair_hfree

/-- **The terminal clauses decided directly** (`pairMate_firstHeadBetween_one`) are the clauses the
general mechanism delivers from `eq:free-first`: the instance test of the chain at the pair. -/
theorem pair_terminal_decided : PairTerminalClauses := by
  have h := SkewRestorationClock.Ribbon.pairMate_firstHeadBetween_one pairMate 0
    (by simp [SkewGluing.translate_zero]) (by rw [pairMate_span]; omega)
    (by rw [pairMate_span]; omega) (by rw [pairMate_span])
  exact ⟨h.2.1, h.2.2⟩

end SkewRestorationClock.Cell
