/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CompositePaired
import SkewRestorationClock.Cell.PairCellPairedWords
import SkewRestorationClock.Cell.Pair20Grid
import SkewRestorationClock.Cell.PairedChartSource

/-!
# `paired_cell_of_composite_translate` at the cell of the `N = 20` pair

Instance of the paired end equality for a source that is a translate of a composite
(`Cell/PairedChartSource`), at the non-ribbon source `pairSrc` with the translation `v = 0`: the
hypotheses are those of the instance `pairCell_paired_of_composite`, so they are satisfiable.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- **`paired_cell_of_composite_translate` at the pair** (`v = 0`): the paired end equality of the
heads of the cell profile `pairCell`, with the source `pairSrc = pairMark' ∘ srcOuter` (a
non-ribbon composite) and its neutral heads from the row strip: no cuts or inclusions of the source
at an intermediate window are used. -/
theorem pairCell_paired_of_translate :
    ∀ x, rhoRow 2 (boardW (Prof.span pairCell) (Prof.properPaddedInverse pairCell) jtSeries) ⬝ᵥ x = 0 →
      InKe 2 (((headA (Prof.span pairCell) 2 (Prof.properPaddedInverse pairCell) jtSeries -
          headT (Prof.span pairCell) 2 3 (Prof.properPaddedInverse pairCell) jtSeries) -
        adj (gram 2 (boardW (Prof.span pairCell) (Prof.properPaddedInverse pairCell) jtSeries))
          (headA (Prof.span pairCell) 2 (Prof.properPaddedInverse pairCell) jtSeries -
            headT (Prof.span pairCell) 2 3 (Prof.properPaddedInverse pairCell) jtSeries)) *ᵥ x) := by
  have hsp : Prof.span pairSrc = 20 := pairSrc_span
  have hspc : Prof.span pairCell = 5 := pairCell_span
  have hm : Prof.span pairMate = Prof.span pairSrc := by rw [pairMate_span, pairSrc_span]
  have hw0 : 0 < Prof.span pairSrc := by rw [hsp]; norm_num
  obtain ⟨CH, IH, hH, h0H, hlH⟩ := isPaddedInverse_cast pairMate (Prof.span pairSrc) hm
  obtain ⟨bc, bt⟩ := pairG_boardCuts
  have cM : IsCut (hm ▸ Prof.properPaddedInverse pairMate :
      Matrix (Fin (Prof.span pairSrc + 1)) (Fin (Prof.span pairSrc + 1)) LambdaField) (2 + 1) :=
    (isCut_cast hm _ 3).2 bc
  have cMT : IsCut (antiT (hm ▸ Prof.properPaddedInverse pairMate :
      Matrix (Fin (Prof.span pairSrc + 1)) (Fin (Prof.span pairSrc + 1)) LambdaField)) (2 + 1) := by
    rw [Strip.antiT_cast hm (Prof.properPaddedInverse pairMate)]
    exact (isCut_cast hm _ 3).2 bt
  have cK : IsCut (Prof.properPaddedInverse pairCell) 3 :=
    isCut_properPadded_generic pairCell (by norm_num) (by rw [hspc]; norm_num) pairCell_heights
  obtain ⟨-, -, k3, k6⟩ := pairSrc_parentCuts
  obtain ⟨c15, c18, -, -⟩ := pairSrc_parentCuts
  -- the words of the first and last windows
  have hini : ∀ j, j ≤ 2 → wordX pairMate.cells j = wordX pairCell.cells j ∧
      wordY pairMate.cells j = wordY pairCell.cells j := by
    intro j hj
    have hj5 : j < 5 + 1 := by omega
    constructor
    · refine wordX_eq_of_iff pairMate pairCell (by rw [pairMate_span]; omega)
        (by rw [hspc]; omega) Iff.rfl ?_ ?_
      · rw [pairMate_span, hspc]; omega
      · rw [mem_profRows_pairCell hj5, pairMate_rows]
        interval_cases j <;> simp
    · refine wordY_eq_of_iff pairMate pairCell (by rw [pairMate_span]; omega)
        (by rw [hspc]; omega) Iff.rfl ?_ ?_
      · rw [pairMate_span, hspc]; omega
      · rw [mem_profCols_pairCell hj5, pairMate_cols]
        interval_cases j <;> simp
  have hterm : ∀ j, j ≤ 2 → wordX pairMate.cells (span srcOuter * 3 + j) = wordX pairCell.cells (3 + j) ∧
      wordY pairMate.cells (span srcOuter * 3 + j) = wordY pairCell.cells (3 + j) := by
    intro j hj
    rw [srcOuter_span]
    have hj5 : 3 + j < 5 + 1 := by omega
    constructor
    · refine wordX_eq_of_iff pairMate pairCell (by rw [pairMate_span]; omega)
        (by rw [hspc]; omega) ?_ ?_ ?_
      · omega
      · rw [pairMate_span, hspc]; omega
      · rw [mem_profRows_pairCell hj5, pairMate_rows]
        interval_cases j <;> simp
    · refine wordY_eq_of_iff pairMate pairCell (by rw [pairMate_span]; omega)
        (by rw [hspc]; omega) ?_ ?_ ?_
      · omega
      · rw [pairMate_span, hspc]; omega
      · rw [mem_profCols_pairCell hj5, pairMate_cols]
        interval_cases j <;> simp
  -- the series of the source and of the cell agree through degree 2
  have e1 : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈
      Finset.univ.image (Prof.properCol pairSrc) ↔
      Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairCell + 1) x ∈
        Finset.univ.image (Prof.properCol pairCell) := by
    intro x
    rw [mem_imgCol, mem_imgCol, Fin.val_castLE, Fin.val_castLE, mem_profCols_pairCell (by omega)]
    fin_cases x <;> simp [pairSrc_cols]
  have e2 : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈
      Finset.univ.image (Prof.properRow pairSrc) ↔
      Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairCell + 1) x ∈
        Finset.univ.image (Prof.properRow pairCell) := by
    intro x
    rw [mem_imgRow, mem_imgRow, Fin.val_castLE, Fin.val_castLE, mem_profRows_pairCell (by omega)]
    fin_cases x <;> simp [pairSrc_rows]
  have e3 : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈
      (Finset.univ.image (Prof.properRow pairSrc)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairCell + 1) x ∈
        (Finset.univ.image (Prof.properRow pairCell)).map Fin.revPerm.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_symm, mem_imgRow,
      mem_imgRow]
    simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE]
    have : Prof.span pairCell + 1 - (x + 1) < 5 + 1 := by omega
    rw [mem_profRows_pairCell this, pairSrc_rows]
    fin_cases x <;> simp [hsp, hspc]
  have e4 : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈
      (Finset.univ.image (Prof.properCol pairSrc)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairCell + 1) x ∈
        (Finset.univ.image (Prof.properCol pairCell)).map Fin.revPerm.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, Fin.revPerm_symm, mem_imgCol,
      mem_imgCol]
    simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE]
    have : Prof.span pairCell + 1 - (x + 1) < 5 + 1 := by omega
    rw [mem_profCols_pairCell this, pairSrc_cols]
    fin_cases x <;> simp [hsp, hspc]
  have hWs : ∀ i, i ≤ 2 → coeff i (boardW (Prof.span pairSrc) (Prof.properPaddedInverse pairSrc)
      jtSeries) = coeff i (boardW (Prof.span pairCell) (Prof.properPaddedInverse pairCell)
        jtSeries) := fun i hi =>
    ((window_heads_of_sel (p := 3) (w := 2) (by omega) (by rw [hsp]; norm_num)
      (Prof.isPaddedInverse_properPaddedInverse pairSrc) (Prof.properPadded_zero_notMem pairSrc)
      (Prof.isPaddedInverse_properPaddedInverse pairCell) (Prof.properPadded_zero_notMem pairCell)
      cK cK pairSrc_cut3 k3 e1 e2 e3 e4).2 i hi).symm
  have hps' : 3 + 2 = Prof.span pairCell := by rw [hspc]
  exact paired_cell_of_composite_translate pairMark'_legal pairMark'_period pairMark'_width
    (by norm_num) srcOuter_connected pairSrc (by norm_num) 0
    (by rw [SkewGluing.translate_zero]; exact pairSrc_cells) pairMate pairCell hm pairSchur hps' hH
    h0H hlH cK cK cM cMT hini hterm hWs

end SkewRestorationClock.Cell
