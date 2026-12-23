/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20Y.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bFirstDirect
import SkewRestorationClock.Cell.N20bEnter
import SkewRestorationClock.Operators.EnterHyps

/-!
# The deviation of `lem:enter` vanishes at the first internal head of the `N = 20` mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`: "If `X_1 = 0`, `eq:free-first` gives the admission test").

`b20Mate_row_eq`: the principal projection block at the window `3` of the proper board of `b20Mate`
differs from the initial one in the first row only (`proj_blk_row_eq`: the inclusion of the first
window in the head is `b20Mate_firstHeadBetween_direct`, by computation).  Hence the deviation `Y`
of `lem:enter` at `3` is zero (`b20Mate_Y_zero`) and `[z^c] Y e_w = 0`, the `hy1` of
`firstHeadBetween_single` (`b20Mate_hy1`).


It witnesses `hy1` at the pair, through `Y = 0`. The conclusion of the first-head argument at
`b20Mate` is `b20Mate_firstHeadBetween_direct` (`N20bFirstDirect`), by computation; the hypotheses
of the consumers are what an instance tests.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix Finset

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
  jtSeries)

/-- The head block at `3` differs from the initial block in the first row only. -/
theorem b20Mate_row_eq : ∀ i : Fin (2 + 1), i ≠ 0 → ∀ j,
    PB 3 3 (2 + 1) i j = PB 0 0 (2 + 1) i j := by
  obtain ⟨hI, hC⟩ := b20Mate_firstHeadBetween_direct.1
  exact proj_blk_row_eq (Prof.isPaddedInverse_properPaddedInverse b20Mate) b20Mate_turn_inv
    (Prof.properPadded_zero_notMem b20Mate) b20Mate_turn_zero b20F_hws b20F_cuts.1
    b20F_cuts.2.1 (by simpa using b20F_cuts.1) hI hC

/-- The deviation of `lem:enter` at `3` is zero. -/
theorem b20Mate_Y_zero (Y : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hY0 : ∀ j, Y 0 j = 0)
    (hp : PB 3 3 (2 + 1) - PB 0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 3 3 (2 + 1) 0) +
        (1 : LambdaField) • Y) :
    ∀ i j, Y i j = 0 := by
  intro i j
  by_cases hi : i = 0
  · subst hi; exact hY0 j
  · have h := congrFun (congrFun hp i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, one_mul, coeffVec_one_eq_single] at h
    rw [b20Mate_row_eq i hi j] at h
    simp [hi] at h
    exact h.symm

/-- `hy1` of `firstHeadBetween_single` at `b20Mate`. -/
theorem b20Mate_hy1 (Y : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField)
    (hY0 : ∀ j, Y 0 j = 0)
    (hp : PB 3 3 (2 + 1) - PB 0 0 (2 + 1) =
      Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 3 3 (2 + 1) 0) +
        (1 : LambdaField) • Y) :
    (Y *ᵥ mono 2 2) ⟨1, by omega⟩ = 0 := by
  rw [mulVec_mono _ le_rfl]
  exact b20Mate_Y_zero Y hY0 hp _ _

end SkewRestorationClock.Cell
