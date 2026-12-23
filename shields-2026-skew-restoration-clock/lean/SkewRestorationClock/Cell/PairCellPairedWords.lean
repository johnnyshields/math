/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.SelectionsOfWords
import SkewRestorationClock.Cell.Pair20Admit

/-!
# `paired_cell_of_words` at the cell of the `N = 20` pair

Instance of `paired_cell_of_words` (`Cell/SelectionsOfWords`) with the source `pairSrc`, the mate
`pairMate` and the cell profile `pairCell`, `(p, w) = (3, 2)`, `b = 18`, neutral window `15`: the word
identifications `hini`, `hterm` of the first and last windows are decided on the flags
(`wordX_eq_of_iff`, `wordY_eq_of_iff`), and the other hypotheses are those of `cellPaired_of_incl`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- Equal flags, equal ends: equal letters of `wordX`. -/
theorem wordX_eq_of_iff {a a' : ℕ} (Q : Profile a) (Q' : Profile a') {k k' : ℕ}
    (hk : k ≤ Prof.span Q) (hk' : k' ≤ Prof.span Q') (h0 : k = 0 ↔ k' = 0)
    (hs : k = Prof.span Q ↔ k' = Prof.span Q') (h : k ∈ profRows Q ↔ k' ∈ profRows Q') :
    wordX Q.cells k = wordX Q'.cells k' := by
  by_cases hz : k = 0
  · have hz' := h0.1 hz
    subst hz hz'
    simp [wordX]
  by_cases hsp : k = Prof.span Q
  · have hsp' := hs.1 hsp
    rw [hsp, hsp', wordX_cells_span, wordX_cells_span]
  · have hsp' : k' ≠ Prof.span Q' := fun e => hsp (hs.2 e)
    have e1 := row_iff_flags Q hk
    have e2 := row_iff_flags Q' hk'
    rcases wordX_binary Q k with a1 | a1 <;> rcases wordX_binary Q' k' with b1 | b1
    · rw [a1, b1]
    · exact absurd (h.2 (e2.1 ⟨b1, hsp'⟩)) (fun hm => by
        have := (e1.2 hm).1; omega)
    · exact absurd (h.1 (e1.1 ⟨a1, hsp⟩)) (fun hm => by
        have := (e2.2 hm).1; omega)
    · rw [a1, b1]

/-- Equal flags, equal ends: equal letters of `wordY`. -/
theorem wordY_eq_of_iff {a a' : ℕ} (Q : Profile a) (Q' : Profile a') {k k' : ℕ}
    (hk : k ≤ Prof.span Q) (hk' : k' ≤ Prof.span Q') (h0 : k = 0 ↔ k' = 0)
    (hs : k = Prof.span Q ↔ k' = Prof.span Q') (h : k ∈ profCols Q ↔ k' ∈ profCols Q') :
    wordY Q.cells k = wordY Q'.cells k' := by
  by_cases hz : k = 0
  · have hz' := h0.1 hz
    subst hz hz'
    simp [wordY]
  by_cases hsp : k = Prof.span Q
  · have hsp' := hs.1 hsp
    rw [hsp, hsp', wordY_cells_span, wordY_cells_span]
  · have hz' : k' ≠ 0 := fun e => hz (h0.2 e)
    have e1 := col_iff_flags Q hk
    have e2 := col_iff_flags Q' hk'
    rcases wordY_binary Q k with a1 | a1 <;> rcases wordY_binary Q' k' with b1 | b1
    · rw [a1, b1]
    · exact absurd (h.2 (e2.1 ⟨b1, hz'⟩)) (fun hm => by
        have := (e1.2 hm).1; omega)
    · exact absurd (h.1 (e1.1 ⟨a1, hz⟩)) (fun hm => by
        have := (e2.2 hm).1; omega)
    · rw [a1, b1]

/-- The columns of the cell profile of the pair. -/
theorem mem_profCols_pairCell {y : ℕ} (hy : y < 5 + 1) :
    y ∈ profCols pairCell ↔ y = 1 ∨ y = 3 := by
  have hx : y < Prof.span pairCell + 1 := by rw [pairCell_span]; exact hy
  rw [← mem_imgCol pairCell ⟨y, hx⟩]
  have h := properCol_iff pairMate_comp1 ⟨y, hx⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have e : ∀ z, z ∈ profCols pairMate ↔ z = 1 ∨ z = 3 ∨ z = 6 ∨ z = 7 ∨ z = 9 ∨ z = 12 ∨ z = 13 ∨
      z = 15 ∨ z = 18 := by
    intro z; rw [pairMate_cols]; simp
  rw [h, mem_compSet_iff, e]
  have hs1 : Prof.span pairCell = 5 := pairCell_span
  have hs2 : Prof.span (compProfile pairMate_comp1) = 5 := pairCell_span
  dsimp only
  omega

/-- The rows of the cell profile of the pair. -/
theorem mem_profRows_pairCell {y : ℕ} (hy : y < 5 + 1) :
    y ∈ profRows pairCell ↔ y = 2 ∨ y = 3 := by
  have hx : y < Prof.span pairCell + 1 := by rw [pairCell_span]; exact hy
  rw [← mem_imgRow pairCell ⟨y, hx⟩]
  have h := properRow_iff pairMate_comp1 ⟨y, hx⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have e : ∀ z, z ∈ profRows pairMate ↔ z = 2 ∨ z = 5 ∨ z = 8 ∨ z = 9 ∨ z = 11 ∨ z = 14 ∨ z = 15 ∨
      z = 17 ∨ z = 18 := by
    intro z; rw [pairMate_rows]; simp
  rw [h, mem_compSet_iff, e]
  have hs1 : Prof.span pairCell = 5 := pairCell_span
  have hs2 : Prof.span (compProfile pairMate_comp1) = 5 := pairCell_span
  dsimp only
  omega


/-- **`paired_cell_of_words` at the pair**: the paired end equality of the heads of the cell profile
`pairCell`, from the source `pairSrc` and the mate `pairMate` through the word identifications of the
first and last windows. -/
theorem pairCell_paired_of_words :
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
  have hterm : ∀ j, j ≤ 2 → wordX pairMate.cells (18 + j) = wordX pairCell.cells (3 + j) ∧
      wordY pairMate.cells (18 + j) = wordY pairCell.cells (3 + j) := by
    intro j hj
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
  have hIp : Incl 2 15 (by omega) (by omega) (Finset.univ.image (Prof.properCol pairSrc))
      (Finset.univ.image (Prof.properRow pairSrc)) := by
    unfold Incl winSel
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, winEmb,
        Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow, mem_imgCol, pairSrc_rows, pairSrc_cols,
        hsp] at hj ⊢ <;>
      fin_cases j <;> simp [Fin.ext_iff, hsp] at hj ⊢
  have hIm : Incl 2 3 (by omega) (by omega)
      ((Finset.univ.image (Prof.properRow pairSrc)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol pairSrc)).map Fin.revPerm.toEmbedding) := by
    unfold Incl winSel
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, winEmb,
        Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow, mem_imgCol, pairSrc_rows, pairSrc_cols,
        hsp] at hj ⊢ <;>
      fin_cases j <;> simp [Fin.ext_iff, hsp] at hj ⊢
  exact paired_cell_of_words pairSrc pairMate pairCell hm pairSchur hw0 (w := 2) (b := 18)
    (p := 3) (a := 15) (a' := 3) (by norm_num) (by norm_num) (by rw [hsp]) (by rw [hspc])
    (by rw [hsp]) (by norm_num) hH h0H hlH cK cK cM cMT hini hterm hWs pairSrc_cut3 c15 c18 k3 k3
    k6 hIp hIm

end SkewRestorationClock.Cell
