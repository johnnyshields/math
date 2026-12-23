/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.OneStartN1
import SkewRestorationClock.Cell.AdmCellEitherReduced

/-!
# `prop_admission_cell_one_free` at the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, the one-start case): the pair of `OneStartN1` (chart source `p4Src`, mate `p4Mate`,
`k = 1`) satisfies every hypothesis of `prop_admission_cell_one_free`: the words of the first and last
windows of the source and the mate agree, the cuts of the cell `K = p4K` at `w + 1` and `p` come from its
heights, `hFreeT` is `p4_hFreeT`, and `hFreeP` is void (the mate opens a cell at the head `1`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation SkewRestorationClock.Probes
  PowerSeries Matrix

theorem p4_hwF : ∀ j, j ≤ 1 → wordX p4Src.cells j = wordX p4Mate.cells j ∧
    wordY p4Src.cells j = wordY p4Mate.cells j := by
  decide +kernel

theorem p4_hwL : ∀ j, j ≤ 1 → wordX p4Src.cells (Prof.span p4Src - j) =
      wordX p4Mate.cells (Prof.span p4Mate - j) ∧
    wordY p4Src.cells (Prof.span p4Src - j) = wordY p4Mate.cells (Prof.span p4Mate - j) := by
  rw [p4Src_span, p4Mate_span]
  decide +kernel

theorem p4K_heights : heightB p4K.cells 1 = 1 ∧ heightB p4K.cells (4 - 1) = 1 := by
  have hb : 9 < Prof.span p4Mate := by rw [p4Mate_span]; norm_num
  have h0c : 0 ∉ profCols p4Mate := fun h => by have := Windows.cols_pos p4Mate h; omega
  have h5 := Strip.hAt_eq_heightB p4Mate h0c (profRows_zero_notMem p4Mate) (k := 5)
    (by rw [p4Mate_span]; norm_num)
  have h7 := Strip.hAt_eq_heightB p4Mate h0c (profRows_zero_notMem p4Mate) (k := 7)
    (by rw [p4Mate_span]; norm_num)
  have e5 : hAt (profRows p4Mate, profCols p4Mate) (5 + 1) = 1 := by
    rw [p4Mate_rows, p4Mate_cols]; decide +kernel
  have e7 : hAt (profRows p4Mate, profCols p4Mate) (7 + 1) = 1 := by
    rw [p4Mate_rows, p4Mate_cols]; decide +kernel
  constructor
  · have := heightB_compProfile p4Mate p4Mate_comp hb (j := 1) (by norm_num)
    change heightB (compProfile p4Mate_comp).cells 1 = 1
    rw [this, show 4 + 1 = 5 from rfl]; omega
  · have := heightB_compProfile p4Mate p4Mate_comp hb (j := 3) (by norm_num)
    change heightB (compProfile p4Mate_comp).cells (4 - 1) = 1
    rw [show 4 - 1 = 3 by rfl, this, show 4 + 3 = 7 from rfl]; omega

theorem p4K_cuts : IsCut (Prof.properPaddedInverse p4K) (1 + 1) ∧
    IsCut (Prof.properPaddedInverse p4K) 4 := by
  obtain ⟨h1, h3⟩ := p4K_heights
  refine ⟨Strip.isCut_properPadded_generic p4K (by norm_num) (by rw [p4K_span]; norm_num)
    (by simpa using h1), Strip.isCut_properPadded_generic p4K (by norm_num)
    (by rw [p4K_span]; norm_num) h3⟩

theorem p4_admission_one_free : AdmitsLegalMark 4 1 p4K.cells := by
  have hK1 : 1 ≤ (compSet (profCols p4Mate) 4 9).card - 1 := by
    rw [p4Mate_cols]; decide +kernel
  exact prop_admission_cell_one_free (M := 4) (k := 1) p4K p4Schur p4Chart_properLegal.1
    p4Chart_isChartOf p4Chart_properLegal.2 p4Mark'_width p4_outerS_data.2.2.2.1
    (by rw [p4Mate_span, p4Src_span]) rfl (by norm_num) p4K_span hK1
    (Profile.isConnectedSkew_cells p4K) p4K_cuts.1 p4K_cuts.2 p4K_windowsAgree
    p4Mate_cells_unique p4K_Kwin
    (fun a l h => h.pos) 
    (fun a l h => by
      obtain ⟨A, B, hc, hl, hA, hB⟩ := h
      obtain ⟨rfl, rfl⟩ := p4_classify hc hl
      omega)
    (Or.inl ⟨1, 4, 9, p4Mate_comp, by norm_num, rfl, by norm_num⟩)
    p4_hwF p4_hwL
    (fun _ => p4_hFreeT)
    (fun h => absurd ⟨1, 4, 9, p4Mate_comp, by norm_num, rfl, by norm_num⟩ h.1)

end SkewRestorationClock.Cell
