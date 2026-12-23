/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CompUnitInstances.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.CompUnitCellRead
import SkewRestorationClock.Compensation.Comp2PairCellRead
import SkewRestorationClock.Cell.PairN20b
import SkewRestorationClock.Compensation.Comp2B20Regular

/-!
# `cellRead_of_profile` at the held mates

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).  The general producer `cellRead_of_profile` gives the `CellRead` of the cell
`[6, 11]` of the `N = 20` mate, and the cell `[9, 14]` of the mate of the `N = 20`b pair, from the
cuts and the flags of the first and last windows alone.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Domino Matrix PowerSeries

/-- The cell `[6, 11]` of the `N = 20` mate as a `CellRead`, from the cuts at `3`, `6`, `12` and the
flags of the first and last windows. -/
theorem pairMate_cellRead_flags : CellRead jtSeries (Prof.properPaddedInverse pairMate)
    (Finset.univ.image (Prof.properCol pairMate)) (Finset.univ.image (Prof.properRow pairMate))
    cellG cellY 3 2
    (jtSeries * uSer jtSeries (Prof.properPaddedInverse pairMate) *
      uSer jtSeries (antiT (Prof.properPaddedInverse pairMate))) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  refine cellRead_of_profile pairMate (g := 6) (y := 11) (by norm_num) (by omega) ?_
    pairG_cut6 pairMate_cut12 (by norm_num) (by norm_num) pairMate_cut3 pairG_boardCuts.2
    ?_ ?_ ?_ ?_
  · rw [pairMate_rows, pairMate_cols, isPosComp_iff_bdd]
    decide +kernel
  · intro c h1 hc
    rw [pairMate_cols]
    interval_cases c <;> decide
  · intro c hc
    rw [pairMate_rows]
    interval_cases c <;> decide
  · intro c h1 hc
    rw [hsp, pairMate_rows]
    interval_cases c <;> decide
  · intro c hc
    rw [hsp, pairMate_cols]
    interval_cases c <;> decide

/-- The cell `[9, 14]` of the mate of the `N = 20`b pair as a `CellRead` (`p = 3`, `w = 2`). -/
theorem b20Mate_cellRead_flags :
    CellRead jtSeries (Prof.properPaddedInverse b20Mate)
    (Finset.univ.image (Prof.properCol b20Mate)) (Finset.univ.image (Prof.properRow b20Mate))
    (⟨9, by rw [b20Mate_span]; norm_num⟩ : Fin (Prof.span b20Mate + 1))
    (⟨14, by rw [b20Mate_span]; norm_num⟩ : Fin (Prof.span b20Mate + 1)) 3 2
    (jtSeries * uSer jtSeries (Prof.properPaddedInverse b20Mate) *
      uSer jtSeries (antiT (Prof.properPaddedInverse b20Mate))) := by
  have hsp : Prof.span b20Mate = 20 := b20Mate_span
  refine cellRead_of_profile b20Mate (g := 9) (y := 14) (by norm_num) (by omega) b20Mate_comp
    (b20Mate_cut_of_hAt 9 (by norm_num) (by norm_num) b20Mate_comp.2.1)
    (by exact b20Mate_cut15) (by norm_num) (by norm_num) b20Mate_cuts.1 b20Mate_cuts.2.2.2.2.1
    ?_ ?_ ?_ ?_
  · intro c h1 hc
    rw [b20Mate_cols]
    interval_cases c <;> decide
  · intro c hc
    rw [b20Mate_rows]
    interval_cases c <;> decide
  · intro c h1 hc
    rw [hsp, b20Mate_rows]
    interval_cases c <;> decide
  · intro c hc
    rw [hsp, b20Mate_cols]
    interval_cases c <;> decide

end SkewRestorationClock.Cell
