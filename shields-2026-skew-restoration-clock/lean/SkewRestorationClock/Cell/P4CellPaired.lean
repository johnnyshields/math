/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PairCellPaired
import SkewRestorationClock.Cell.P4Final
import SkewRestorationClock.Cell.P4SrcW

/-!
# The paired end equality of the cell of the `p = 4` pair, from the source and the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, l. 586-589) at `(p, w) = (4, 1)`: the profiles `p4Mate` (the board with neutral heads at the
window `12`) and `p4Src` (the board whose component `[8, 13]` is the cell), both of span `17`, and the
cell board `K` of span `5`.  `cellPaired4_of_incl` is the paired end equality of the cell board with
the selection `{1, 2, 4}`, `{1, 2, 4}`, derived from `paired_board_of_incl` in the same way as
`cellPaired_of_incl`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

private theorem p4C124_not_zero : (0 : Fin (5 + 1)) ∉ p4C124 := by decide

private theorem p4C124_not_last : Fin.last 5 ∉ p4C124 := by decide

/-- **The paired end equality of the cell of the `p = 4` pair, from the source and the mate**
(tex l. 586-589), at width one. -/
theorem cellPaired4_of_incl {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    (hY : IsPaddedInverse (mulMat 5 jtSeries) K p4C124 p4C124) (hc2 : IsCut K 2) (hc4 : IsCut K 4)
    {W : LambdaField⟦X⟧} (hW : ∀ i, i ≤ 1 → coeff i (boardW 5 K jtSeries) = coeff i W) :
    ∀ x, rhoRow 1 W ⬝ᵥ x = 0 →
      InKe 1 (((p4N0 K - p4Np K) - adj (gram 1 W) (p4N0 K - p4Np K)) *ᵥ x) := by
  have hsp : Prof.span p4Mate = 17 := p4Mate_span
  have hm : Prof.span p4Src = Prof.span p4Mate := by rw [p4Src_span, p4Mate_span]
  have hw0 : 0 < Prof.span p4Mate := by rw [hsp]; norm_num
  obtain ⟨CH, IH, hH, h0H, hlH⟩ := isPaddedInverse_cast p4Src (Prof.span p4Mate) hm
  obtain ⟨bc, bt, -, -⟩ := p4G_boardCuts
  have cM : IsCut (hm ▸ Prof.properPaddedInverse p4Src :
      Matrix (Fin (Prof.span p4Mate + 1)) (Fin (Prof.span p4Mate + 1)) LambdaField) 2 :=
    (isCut_cast hm _ 2).2 bc
  have cMT : IsCut (antiT (hm ▸ Prof.properPaddedInverse p4Src :
      Matrix (Fin (Prof.span p4Mate + 1)) (Fin (Prof.span p4Mate + 1)) LambdaField)) 2 := by
    rw [Strip.antiT_cast hm (Prof.properPaddedInverse p4Src)]
    exact (isCut_cast hm _ 2).2 bt
  obtain ⟨s0, t0⟩ := p4M_cut2
  obtain ⟨s1, s2, t1, t2⟩ := p4M_parentCuts
  have hsum0 := (hsum_of_profiles' p4Mate p4Src hm p4Schur.symm hw0 0 (1 + 1)).symm
  have hsumb := (hsum_of_profiles' p4Mate p4Src hm p4Schur.symm hw0 16 (1 + 1)).symm
  have e1 : ∀ x : Fin (1 + 1), Fin.castLE (by omega : 1 + 1 ≤ Prof.span p4Mate + 1) x ∈
      Finset.univ.image (Prof.properCol p4Mate) ↔
      Fin.castLE (by omega : 1 + 1 ≤ 5 + 1) x ∈ p4C124 := by
    intro x
    rw [mem_imgCol]
    fin_cases x <;> simp [p4Mate_cols, p4C124]
  have e2 : ∀ x : Fin (1 + 1), Fin.castLE (by omega : 1 + 1 ≤ Prof.span p4Mate + 1) x ∈
      Finset.univ.image (Prof.properRow p4Mate) ↔
      Fin.castLE (by omega : 1 + 1 ≤ 5 + 1) x ∈ p4C124 := by
    intro x
    rw [mem_imgRow]
    fin_cases x <;> simp [p4Mate_rows, p4C124]
  have e3 : ∀ x : Fin (1 + 1), Fin.castLE (by omega : 1 + 1 ≤ Prof.span p4Mate + 1) x ∈
      (Finset.univ.image (Prof.properRow p4Mate)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : 1 + 1 ≤ 5 + 1) x ∈ p4C124.map Fin.revPerm.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow]
    simp only [p4C124, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p4Mate_rows]
    fin_cases x <;> simp [hsp]
  have e4 : ∀ x : Fin (1 + 1), Fin.castLE (by omega : 1 + 1 ≤ Prof.span p4Mate + 1) x ∈
      (Finset.univ.image (Prof.properCol p4Mate)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : 1 + 1 ≤ 5 + 1) x ∈ p4C124.map Fin.revPerm.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol]
    simp only [p4C124, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p4Mate_cols]
    fin_cases x <;> simp [hsp]
  have hWs : ∀ i, i ≤ 1 → coeff i (boardW (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate)
      jtSeries) = coeff i (boardW 5 K jtSeries) := fun i hi =>
    ((window_heads_of_sel (p := 4) (w := 1) (by norm_num) (by rw [hsp]; norm_num)
      (Prof.isPaddedInverse_properPaddedInverse p4Mate) (Prof.properPadded_zero_notMem p4Mate)
      hY p4C124_not_zero hc2 hc4 s0 t0 e1 e2 e3 e4).2 i hi).symm
  have hCF : ∀ x : Fin (1 + 1), Fin.castLE (by omega : 1 + 1 ≤ Prof.span p4Mate + 1) x ∈ CH ↔
      Fin.castLE (by omega : 1 + 1 ≤ 5 + 1) x ∈ p4C124 := by
    intro x
    rw [(cast_sel_iff p4Mate p4Src hm hH _).1]
    fin_cases x <;> simp [p4Src_cols, p4C124]
  have hIF : ∀ x : Fin (1 + 1), Fin.castLE (by omega : 1 + 1 ≤ Prof.span p4Mate + 1) x ∈ IH ↔
      Fin.castLE (by omega : 1 + 1 ≤ 5 + 1) x ∈ p4C124 := by
    intro x
    rw [(cast_sel_iff p4Mate p4Src hm hH _).2]
    fin_cases x <;> simp [p4Src_rows, p4C124]
  have hCT : ∀ x : Fin (1 + 1), Fin.castLE (by omega : 1 + 1 ≤ Prof.span p4Mate + 1) x ∈
      IH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : 1 + 1 ≤ 5 + 1) x ∈ p4C124.map Fin.revPerm.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm,
      (cast_sel_iff p4Mate p4Src hm hH _).2]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p4Src_rows, p4C124]
    fin_cases x <;> simp [hsp]
  have hIT : ∀ x : Fin (1 + 1), Fin.castLE (by omega : 1 + 1 ≤ Prof.span p4Mate + 1) x ∈
      CH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : 1 + 1 ≤ 5 + 1) x ∈ p4C124.map Fin.revPerm.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm,
      (cast_sel_iff p4Mate p4Src hm hH _).1]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p4Src_cols, p4C124]
    fin_cases x <;> simp [hsp]
  have hIp : Incl 1 12 (by omega) (by omega) (Finset.univ.image (Prof.properCol p4Mate))
      (Finset.univ.image (Prof.properRow p4Mate)) := by
    unfold Incl winSel
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, winEmb,
        Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow, mem_imgCol, p4Mate_rows, p4Mate_cols,
        hsp] at hj ⊢ <;>
      fin_cases j <;> simp [Fin.ext_iff, hsp] at hj ⊢
  have hIm : Incl 1 4 (by omega) (by omega)
      ((Finset.univ.image (Prof.properRow p4Mate)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol p4Mate)).map Fin.revPerm.toEmbedding) := by
    unfold Incl winSel
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, winEmb,
        Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow, mem_imgCol, p4Mate_rows, p4Mate_cols,
        hsp] at hj ⊢ <;>
      fin_cases j <;> simp [Fin.ext_iff, hsp] at hj ⊢
  have main := paired_board_of_incl (m := Prof.span p4Mate) (s := 5) (w := 1) (b := 16) (p := 4)
    (a := 12) (a' := 4) (by rw [hsp]) (by norm_num) (by rw [hsp]) (by norm_num)
    (Prof.isPaddedInverse_properPaddedInverse p4Mate) (Prof.properPadded_zero_notMem p4Mate)
    (Prof.properPadded_last_notMem p4Mate) hH h0H hlH hY p4C124_not_zero p4C124_not_last hc2 hc4
    cM cMT hCF hIF hCT hIT hsum0 hsumb hWs s0 s1 s2 t0 t1 t2 hIp hIm
  intro x hx
  rw [← rhoRow_congr hW] at hx
  rw [← gram_congr hW]
  exact main x hx

end SkewRestorationClock.Cell
