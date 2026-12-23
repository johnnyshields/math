/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.AdmCellEitherClosed
import SkewRestorationClock.Cell.FreeStopB20Final
import SkewRestorationClock.Cell.FreeStopB20K1Inst

/-!
# `prop:admission` in the cell setting at the `N = 20`b pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`) at the cell `[9, 14]` of the mate of the `N = 20`b pair (`p = 3`, `w = 2`, `M = 6`, `k = 2`).

`b20_prop_admission_cell_closed` is `prop_admission_cell_closed` for the source `b20Partner` with the chart
`b20ChartP`, the mate `b20Mate` and `K = b20Cell`, every hypothesis a theorem: the setting (`b20Schur`,
`b20ChartP_proper`, `b20Partner_chartOf`, the cells and the flags of the mate, the large component `[9, 14]`, the
end words, `b20Cell_windowsAgree`, the cuts of `K`), `StopCases` (the first alternative, over the empty range
`2 ≤ j < 2`), the spanning input `hSpan` (vacuous: the first rows of both source heads agree at the entry `w`,
both corners being zero) and the one-start inputs `hFreeT`, `hFreeP` (vacuous: the large component starts at the
grid index `3`, not `1`, and ends at `4 ≠ M - 1`; they are used only for `k = 1`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Windows PowerSeries Matrix

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3200000 in
/-- **The cell of the `N = 20`b mate admits a legal mark, from `prop_admission_cell_closed`.** -/
theorem b20_prop_admission_cell_closed : AdmitsLegalMark 3 2 b20Cell.cells := by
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
  exact prop_admission_cell_closed (r := _) (kK := _) (p := 3) (w := 2) (M := 6) (k := 2)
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
    (Or.inl fun j hj hj2 => by omega)
    (by
      intro D hLF hLH eF heF hwF' d hd0 hdw hA hD
      exfalso
      have hd2 : d = Fin.last 2 := Fin.ext (by have := d.2; simp; omega)
      subst hd2
      apply hD
      change Operators.blk D.LF 3 3 (2 + 1) 0 (Fin.last 2) =
        Operators.blk (antiT D.LF) 3 3 (2 + 1) 0 (Fin.last 2)
      rw [hLF]
      exact b20Partner_corner_zero.1.trans b20Partner_corner_zero.2.symm)
    (by
      rintro ⟨⟨l, hl⟩, -⟩
      have := (hlc 1 l hl).1; omega)
    (by
      rintro ⟨-, ⟨a, l, hl, hal⟩⟩
      have := hlc a l hl; omega)

end SkewRestorationClock.Cell
