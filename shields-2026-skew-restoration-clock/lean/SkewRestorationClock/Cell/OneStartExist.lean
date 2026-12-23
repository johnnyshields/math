/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.OneStartN2
import SkewRestorationClock.Cell.FreeFirstExist

/-!
# Witnesses for `hFreeP_of_exists_cell` and `hFreeT_of_exists_cell`

At the `p = 4`, `w = 1` pair of `OneStartN1` (mate `p4Mate`, one cell `[4, 9]`, head `1` covered,
last head free) and at the source as its own mate (`p4Src`, head `1` free, last head covered) every
hypothesis of the two theorems holds.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation SkewRestorationClock.Probes
  PowerSeries Matrix

/-- `hFreeT_of_exists_cell` at the `p = 4`, `w = 1` pair. -/
theorem p4_hFreeT_exists :
    ∀ x, rhoRow 1 (boardW (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span p4Mate) (antiT (Prof.properPaddedInverse p4Mate)) jtSeries)
          4 4 (1 + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span p4Mate) (antiT (Prof.properPaddedInverse p4Mate)) jtSeries)
          (Prof.span p4Mate - 1) (Prof.span p4Mate - 1) (1 + 1) *ᵥ x := by
  obtain ⟨hini, hterm⟩ := words_of_WA p4Mate p4K (p := 4) (w := 1) (by norm_num) p4K_span
    (by rw [p4Mate_span]; norm_num) p4K_windowsAgree
  obtain ⟨⟨l, hl⟩, hno⟩ := p4Mate_pattern_T
  exact hFreeT_of_exists_cell (M' := 3) p4K p4Schur p4Chart_properLegal.1 p4Chart_isChartOf
    p4Chart_properLegal.2 p4Mark'_width p4_outerS_data.2.2.2.1 p4K_span hini hterm
    p4Mate_cells_unique p4K_Kwin ⟨⟨1, l, hl⟩, hno⟩

/-- `hFreeP_of_exists_cell` at the `p = 4`, `w = 1` source as its own mate. -/
theorem p4_hFreeP_exists :
    ∀ x, rhoRow 1 (boardW (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) 4 4
          (1 + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
          (Prof.span p4Src - 1) (Prof.span p4Src - 1) (1 + 1) *ᵥ x := by
  obtain ⟨hini, hterm⟩ := words_of_WA p4Src p4K' (p := 4) (w := 1) (by norm_num) p4K'_span
    (by rw [p4Src_span]; norm_num) p4K'_windowsAgree
  obtain ⟨hn1, a, l, hl, -⟩ := p4Src_pattern_P
  exact hFreeP_of_exists_cell (M' := 3) p4K' rfl p4Chart_properLegal.1 p4Chart_isChartOf
    p4Chart_properLegal.2 p4Mark'_width p4_outerS_data.2.2.2.1 p4K'_span hini hterm
    p4Src_cells_unique p4K'_Kwin ⟨hn1, a, l, hl⟩

end SkewRestorationClock.Cell
