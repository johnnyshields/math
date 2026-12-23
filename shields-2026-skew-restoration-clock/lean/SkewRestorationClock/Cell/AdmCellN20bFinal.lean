/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.AdmCellEitherFinalK
import SkewRestorationClock.Cell.FreeStopB20Final
import SkewRestorationClock.Cell.FreeStopB20K1Inst

/-!
# `prop:admission` in the cell setting at the `N = 20`b pair, from the final statement

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`) at the cell `[9, 14]` of the mate of the `N = 20`b pair (`p = 3`, `w = 2`, `M = 6`,
`k = 2`).

`b20_prop_admission_cell_final` is `prop_admission_cell_either_final'` for the source `b20Partner` with the
chart `b20ChartP`, the mate `b20Mate` and `K = b20Cell`.  Besides the setting facts, the only input of the
statement is `0 < w`: no
`StopCases`, no spanning input and no free-first input is supplied.  Both mate corners vanish at the first
head here, so the dichotomy of `stopCases_either` selects the original or the half-turned data inside the
theorem; the half-turned cell setting of the pair is not instantiated by this statement.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Windows PowerSeries Matrix

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3200000 in
/-- **The cell of the `N = 20`b mate admits a legal mark, from x.** -/
theorem b20_prop_admission_cell_final : AdmitsLegalMark 3 2 b20Cell.cells := by
  have hm := b20Mate_span_eq
  obtain ⟨hini, hterm⟩ := hini_hterm_of_windowsAgree b20Mate b20Cell (b := 18) (p := 3) (w := 2)
    (by norm_num) (by norm_num) (by rw [b20Mate_span]) (by rw [b20Cell_span]) b20Cell_windowsAgree
  have hLC3 : LargeComp b20Mate 3 2 3 1 := ⟨9, 14, b20Mate_comp, by norm_num, by norm_num,
    by norm_num⟩
  have hlc : ∀ a l, LargeComp b20Mate 3 2 a l → a = 3 ∧ l = 1 := by
    rintro a l ⟨A, B, hc, hl, hA, hB⟩
    have h5 := b20Mate_cells_unique A B hc hl
    have h9 := b20Mate_span5 A (by rw [← h5]; exact hc)
    omega
  have c3 : IsCut (Prof.properPaddedInverse b20Cell) 3 :=
    Strip.isCut_properPadded_generic b20Cell (by norm_num) (by rw [b20Cell_span]; norm_num)
      (by simpa using b20Cell_heights)
  exact prop_admission_cell_either_final' (r := _) (kK := _) (p := 3) (w := 2) (M := 6) (k := 2)
    (P₁ := b20Partner) (P₂ := b20Mate) b20Cell b20Schur.symm b20ChartP_proper.1
    b20Partner_chartOf b20ChartP_proper.2 b20ChartP_width' b20ChartP_span' hm (by norm_num)
    (by norm_num) (by rw [b20Cell_span])
    (by rw [b20Mate_cols]; decide +kernel)
    (Profile.isConnectedSkew_cells b20Cell) c3 c3 b20Cell_windowsAgree
    (fun A B h hl => b20Mate_cells_unique A B h (by omega)) b20_Kwin
    (fun a l h => by have := (hlc a l h).1; omega)
    (fun a l h => by have := hlc a l h; omega)
    (Or.inr ⟨3, 1, hLC3, by norm_num⟩)
    b20_words_first b20_words_last (by norm_num)

end SkewRestorationClock.Cell
