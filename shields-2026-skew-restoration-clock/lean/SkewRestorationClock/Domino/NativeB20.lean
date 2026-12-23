/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Domino.NativeOfIncl

/-!
# Native thin heads at the `N = 20b` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:native-pair`) at the chart `b20ChartP` (pitch `3`, width `2`, outer span `6`), whose thin
heads `1` and `5` have both source corners zero.

`b20Mate_native`, `b20Partner_native`: the rows `i ≥ 1` of the principal block at the window `3 j`
of the proper board, and at `(6 - j) 3` of its turn, are those of the initial block, at `j = 1` and
`j = 5`, for the mate `b20Mate` and for the source `b20Partner`; both readings, head `5` included.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid SkewRestorationClock.Cell

theorem b20_thinAt {j : ℕ} (hj : j = 1 ∨ j = 5) : ThinAt b20ChartP.D j := by
  rcases hj with rfl | rfl <;> (show ThinAt b20OuterP _; unfold ThinAt; decide +kernel)

theorem b20Mate_native {j : ℕ} (hj : j = 1 ∨ j = 5) :
    WindowRowsAgree b20ChartP.ω.width (j * 3) (Prof.properPaddedInverse b20Mate) ∧
      WindowRowsAgree b20ChartP.ω.width ((5 + 1 - j) * 3)
        (antiT (Prof.properPaddedInverse b20Mate)) :=
  windowRowsAgree_of_thinInclAt b20ChartP_proper b20Partner_chartOf
    b20Mate.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact b20Schur) b20Mate 0
    SkewGluing.translate_zero.symm b20ChartP_span b20Mate_thinInclAt
    (by omega) (by omega) (b20_thinAt hj)

theorem b20Partner_native {j : ℕ} (hj : j = 1 ∨ j = 5) :
    WindowRowsAgree b20ChartP.ω.width (j * 3) (Prof.properPaddedInverse b20Partner) ∧
      WindowRowsAgree b20ChartP.ω.width ((5 + 1 - j) * 3)
        (antiT (Prof.properPaddedInverse b20Partner)) :=
  windowRowsAgree_of_thinInclAt b20ChartP_proper b20Partner_chartOf
    b20Partner.isConnectedSkew_cells rfl b20Partner 0
    SkewGluing.translate_zero.symm b20ChartP_span b20Partner_thinInclAt
    (by omega) (by omega) (b20_thinAt hj)

end SkewRestorationClock.Domino
