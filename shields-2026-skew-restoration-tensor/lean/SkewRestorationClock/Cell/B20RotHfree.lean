/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20RotHfree.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.B20RotE
import SkewRestorationClock.Compensation.Comp2B20Diff
import SkewRestorationClock.Domino.InitPlain

/-!
# `eq:free-first` in the minus read at the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`, the read `σ = -1`).

`b20Mate_hfree_minus`: on `ker ρ_W`, with `W` the series of the proper board of `b20Mate`, the
principal blocks of the projection of the turned board at the first internal head `3` and at the
terminal window `18` act alike.  It is `b20R_hfree` for the half-turned pair, transported along
`properPaddedInverse_rotate` (`b20RW_eq`, `blk_turn_eq`).


It witnesses `eq:free-first` in the minus read (`b20Mate_hfree_minus`).  The conclusion of the
first-head argument at `b20Mate` is `b20Mate_firstHeadBetween_direct` (`N20bFirstDirect`), by
computation; the hypotheses of the consumers are what an instance tests.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words Matrix PowerSeries

/-- The series `W` of the proper board of the half-turn is that of the board. -/
theorem b20RW_eq : b20RW = b20W := by
  have e := SkewRestorationClock.Domino.span_rotate_eq (P := b20Mate)
  have hrot := properPaddedInverse_rotate b20Mate
  obtain ⟨h1, h2⟩ :=
    SkewRestorationClock.Domino.unitU_cast_pair e (Prof.properPaddedInverse b20Mate.rotate)
  rw [hrot] at h1 h2
  rw [Operators.antiT_antiT] at h2
  unfold b20RW b20W boardW wOf
  rw [← h1, ← h2]
  ring

/-- A head block of the turned board is the head block of the proper board of the half-turn. -/
theorem blk_turn_eq (a l : ℕ) :
    Operators.blk (projOp (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate))
      jtSeries) a a l =
    Operators.blk (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries)
      a a l := by
  have e := SkewRestorationClock.Domino.span_rotate_eq (P := b20Mate)
  have hrot := properPaddedInverse_rotate b20Mate
  have := blk_projOp_cast b20Mate.rotate e a l
  unfold castBoard at this
  rw [hrot] at this
  exact this

/-- **`eq:free-first` in the minus read.** -/
theorem b20Mate_hfree_minus : ∀ x, rhoRow 2 b20W ⬝ᵥ x = 0 →
    Operators.blk (projOp (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate))
        jtSeries) 3 3 (2 + 1) *ᵥ x =
      Operators.blk (projOp (Prof.span b20Mate) (antiT (Prof.properPaddedInverse b20Mate))
        jtSeries) 18 18 (2 + 1) *ᵥ x := by
  intro x hx
  rw [← b20RW_eq] at hx
  rw [blk_turn_eq, blk_turn_eq]
  exact b20R_hfree x hx

end SkewRestorationClock.Cell
