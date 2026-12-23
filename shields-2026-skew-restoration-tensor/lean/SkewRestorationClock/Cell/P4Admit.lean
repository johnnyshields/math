/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/P4Admit.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairedW1Hop
import SkewRestorationClock.Cell.P4MateGram

/-!
# The admission test at the cell of the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:admit-test`, `prop:admission`, the case `X_1 = 0`).

The cell of the mate `p4Src` (`p4Cell`, the component `[8, 13]`) has the heights `H_K(1) = 1`,
`H_K(3) = 1` and the cuts of its proper board at `2` and `4`.  The operator condition
`π (A - T)|_{R_0} = 0` of `lem:admit-test` holds (`hop_w1`: the entries `K_{1,0}` and `K_{p+1,p}`
vanish because column `0` and row `p + 1` are not selected), so `admitsLegalMark_of_heights` gives
a legal mark of pitch `4` and width `1` with inner `p4Cell.cells` (`p4Cell_admits`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

theorem p4Cell_heights : heightB p4Cell.cells 1 = 1 ∧ heightB p4Cell.cells (4 - 1) = 1 := by
  have hb : 13 < Prof.span p4Src := by rw [p4Src_span]; norm_num
  have h10 : hAt (profRows p4Src, profCols p4Src) (9 + 1) = 1 := by
    rw [p4Src_rows, p4Src_cols]; decide +kernel
  have h12 : hAt (profRows p4Src, profCols p4Src) (11 + 1) = 1 := by
    rw [p4Src_rows, p4Src_cols]; decide +kernel
  have e9 := p4G_height 9 (by norm_num)
  have e11 := p4G_height 11 (by norm_num)
  constructor
  · have := heightB_compProfile p4Src p4Src_comp hb (j := 1) (by norm_num)
    change heightB (compProfile p4Src_comp).cells 1 = 1
    rw [this]; norm_num; omega
  · have := heightB_compProfile p4Src p4Src_comp hb (j := 4 - 1) (by norm_num)
    change heightB (compProfile p4Src_comp).cells (4 - 1) = 1
    rw [this]; norm_num; omega

/-- **`π (A - T)|_{R_0} = 0` for the cell of the pair.** -/
theorem p4Cell_hop : ∀ x, rhoRow 1 (boardW (Prof.span p4Cell)
      (Prof.properPaddedInverse p4Cell) jtSeries) ⬝ᵥ x = 0 →
    InKe 1 ((headA (Prof.span p4Cell) 1 (Prof.properPaddedInverse p4Cell) jtSeries -
      headT (Prof.span p4Cell) 1 4 (Prof.properPaddedInverse p4Cell) jtSeries) *ᵥ x) := by
  obtain ⟨hH1, hH3⟩ := p4Cell_heights
  have hsp := p4Cell_span
  have hY := Prof.isPaddedInverse_properPaddedInverse p4Cell
  have c2 : IsCut (Prof.properPaddedInverse p4Cell) (1 + 1) :=
    isCut_properPadded_generic p4Cell (by norm_num) (by rw [hsp]; norm_num) (by simpa using hH1)
  have c4 : IsCut (Prof.properPaddedInverse p4Cell) 4 :=
    isCut_properPadded_generic p4Cell (by norm_num) (by rw [hsp]; norm_num) hH3
  have hlastC : Fin.last (Prof.span p4Cell) ∉ Finset.univ.image (Prof.properCol p4Cell) := by
    rw [mem_imgCol]
    intro h
    have := cols_lt_span p4Cell h
    simp at this
  have hzeroI : (0 : Fin (Prof.span p4Cell + 1)) ∉ Finset.univ.image (Prof.properRow p4Cell) := by
    rw [mem_imgRow]
    exact fun h => profRows_zero_notMem p4Cell h
  have H := hop_w1_gen (m := Prof.span p4Cell) (p := 4) (by rw [hsp]) (by norm_num)
    (fun j => hY.row_eq_zero 0 (Prof.properPadded_zero_notMem p4Cell) j)
    (fun c => hY.col_eq_zero c _ (Prof.properPadded_last_notMem p4Cell)) c2 c4
    (hY.col_eq_zero 1 0 hzeroI)
    (fun h => hY.row_eq_zero _ hlastC _)
  intro x hx
  exact H x hx

end SkewRestorationClock.Cell

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words

/-- **The conclusion of `prop:admission` at the cell of the `p = 4`, `w = 1` pair**, from the
admission test. -/
theorem p4Cell_admits : AdmitsLegalMark 4 1 p4Cell.cells := by
  obtain ⟨hH1, hH3⟩ := p4Cell_heights
  exact admitsLegalMark_of_heights p4Cell (by norm_num) (by norm_num)
    p4Cell.isConnectedSkew_cells p4Cell_span hH1 hH3 p4Cell_hop

end SkewRestorationClock.Cell
