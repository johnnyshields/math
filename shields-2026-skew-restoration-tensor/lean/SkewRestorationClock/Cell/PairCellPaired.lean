/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairCellPaired.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceNeutralIncl
import SkewRestorationClock.Cell.Pair20Paired
import SkewRestorationClock.Cell.Pair20MateGram
import SkewRestorationClock.Cell.Pair20SrcW

/-!
# The paired end equality of the cell of the `N = 20` pair, from the source and the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, l. 586-589) at `(p, w) = (3, 2)`: the source `pairSrc` and the mate `pairMate`, both of span
`20`, with the cell board `K` of span `5`.  `cellPaired_of_incl` has the statement of `cell_paired` and is
proved from `paired_board_of_incl`, whose hypotheses are discharged here:

* the paired end sums of the source and the mate (`hsum_of_profiles'` at the windows `0` and `18`);
* the window identifications of the mate (selections of the first window: `pairMate` columns `{1, 3, ..}`
  against `{1, 3}`, rows against `{2, 3}`; the cuts of the mate board);
* the neutral heads of the source at the window `15`: the inclusions `Incl` of `lem:include`
  (a decision on the flags) and the cuts of the source board at `3, 15, 18` and of its turn at `3, 6`;
* the series `W` of the source board against that of `K` through degree `2` (`window_heads_of_sel`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- The selection of a transported proper board of `PH`, as values. -/
theorem cast_sel_iff {n n' : ℕ} (PF : Profile n) (PH : Profile n') (hm : Prof.span PH = Prof.span PF)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (y : Fin (Prof.span PF + 1)) :
    (y ∈ CH ↔ (y : ℕ) ∈ profCols PH) ∧ (y ∈ IH ↔ (y : ℕ) ∈ profRows PH) := by
  obtain ⟨hc, hi⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  have hy : (y : ℕ) < Prof.span PH + 1 := by rw [hm]; exact y.2
  refine ⟨?_, ?_⟩
  · rw [← mem_natSet_iff, hc, mem_natSet]
    have := mem_imgCol PH ⟨y, hy⟩
    constructor
    · rintro ⟨x, hx, hxy⟩
      have : x = ⟨y, hy⟩ := Fin.ext hxy
      subst this
      exact (mem_imgCol PH _).1 hx
    · intro h
      exact ⟨⟨y, hy⟩, (mem_imgCol PH ⟨y, hy⟩).2 h, rfl⟩
  · rw [← mem_natSet_iff, hi, mem_natSet]
    constructor
    · rintro ⟨x, hx, hxy⟩
      have : x = ⟨y, hy⟩ := Fin.ext hxy
      subst this
      exact (mem_imgRow PH _).1 hx
    · intro h
      exact ⟨⟨y, hy⟩, (mem_imgRow PH ⟨y, hy⟩).2 h, rfl⟩

private theorem pairC13_not_zero : (0 : Fin (5 + 1)) ∉ pairC13 := by decide

private theorem pairI23_not_last : Fin.last 5 ∉ pairI23 := by decide

/-- **The paired end equality of the cell of the `N = 20` pair, from the source and the mate**
(tex l. 586-589): the statement of `cell_paired`, derived from `paired_board_of_incl`. -/
theorem cellPaired_of_incl {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    (hY : IsPaddedInverse (mulMat 5 jtSeries) K pairC13 pairI23) (hc : IsCut K 3)
    {W : LambdaField⟦X⟧} (hW : ∀ i, i ≤ 2 → coeff i (boardW 5 K jtSeries) = coeff i W) :
    ∀ x, rhoRow 2 W ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 W) (cellN0 K - cellNp K)) *ᵥ x) := by
  have hsp : Prof.span pairSrc = 20 := pairSrc_span
  have hm : Prof.span pairMate = Prof.span pairSrc := by rw [pairMate_span, pairSrc_span]
  have hw0 : 0 < Prof.span pairSrc := by rw [hsp]; norm_num
  obtain ⟨CH, IH, hH, h0H, hlH⟩ := isPaddedInverse_cast pairMate (Prof.span pairSrc) hm
  obtain ⟨bc, bt⟩ := pairG_boardCuts
  have cM : IsCut (hm ▸ Prof.properPaddedInverse pairMate :
      Matrix (Fin (Prof.span pairSrc + 1)) (Fin (Prof.span pairSrc + 1)) LambdaField) 3 :=
    (isCut_cast hm _ 3).2 bc
  have cMT : IsCut (antiT (hm ▸ Prof.properPaddedInverse pairMate :
      Matrix (Fin (Prof.span pairSrc + 1)) (Fin (Prof.span pairSrc + 1)) LambdaField)) 3 := by
    rw [Strip.antiT_cast hm (Prof.properPaddedInverse pairMate)]
    exact (isCut_cast hm _ 3).2 bt
  obtain ⟨-, -, k3, k6⟩ := pairSrc_parentCuts
  obtain ⟨c15, c18, -, -⟩ := pairSrc_parentCuts
  have hsum0 := (hsum_of_profiles' pairSrc pairMate hm pairSchur hw0 0 (2 + 1)).symm
  have hsumb := (hsum_of_profiles' pairSrc pairMate hm pairSchur hw0 18 (2 + 1)).symm
  have e1 : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈
      Finset.univ.image (Prof.properCol pairSrc) ↔
      Fin.castLE (by omega : 2 + 1 ≤ 5 + 1) x ∈ pairC13 := by
    intro x
    rw [mem_imgCol]
    fin_cases x <;> simp [pairSrc_cols, pairC13]
  have e2 : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈
      Finset.univ.image (Prof.properRow pairSrc) ↔
      Fin.castLE (by omega : 2 + 1 ≤ 5 + 1) x ∈ pairI23 := by
    intro x
    rw [mem_imgRow]
    fin_cases x <;> simp [pairSrc_rows, pairI23]
  have e3 : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈
      (Finset.univ.image (Prof.properRow pairSrc)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : 2 + 1 ≤ 5 + 1) x ∈ pairI23.map Fin.revPerm.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairSrc_rows, pairI23]
    fin_cases x <;> simp [hsp]
  have e4 : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈
      (Finset.univ.image (Prof.properCol pairSrc)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : 2 + 1 ≤ 5 + 1) x ∈ pairC13.map Fin.revPerm.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairSrc_cols, pairC13]
    fin_cases x <;> simp [hsp]
  have hWs : ∀ i, i ≤ 2 → coeff i (boardW (Prof.span pairSrc) (Prof.properPaddedInverse pairSrc)
      jtSeries) = coeff i (boardW 5 K jtSeries) := fun i hi =>
    ((window_heads_of_sel (p := 3) (w := 2) (by norm_num) (by rw [hsp]; norm_num)
      (Prof.isPaddedInverse_properPaddedInverse pairSrc) (Prof.properPadded_zero_notMem pairSrc)
      hY pairC13_not_zero hc hc pairSrc_cut3 k3 e1 e2 e3 e4).2 i hi).symm
  have hCF : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈ CH ↔
      Fin.castLE (by omega : 2 + 1 ≤ 5 + 1) x ∈ pairC13 := by
    intro x
    rw [(cast_sel_iff pairSrc pairMate hm hH _).1]
    fin_cases x <;> simp [pairMate_cols, pairC13]
  have hIF : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈ IH ↔
      Fin.castLE (by omega : 2 + 1 ≤ 5 + 1) x ∈ pairI23 := by
    intro x
    rw [(cast_sel_iff pairSrc pairMate hm hH _).2]
    fin_cases x <;> simp [pairMate_rows, pairI23]
  have hCT : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈
      IH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : 2 + 1 ≤ 5 + 1) x ∈ pairI23.map Fin.revPerm.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm,
      (cast_sel_iff pairSrc pairMate hm hH _).2]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_rows, pairI23]
    fin_cases x <;> simp [hsp]
  have hIT : ∀ x : Fin (2 + 1), Fin.castLE (by omega : 2 + 1 ≤ Prof.span pairSrc + 1) x ∈
      CH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : 2 + 1 ≤ 5 + 1) x ∈ pairC13.map Fin.revPerm.toEmbedding := by
    intro x
    rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm,
      (cast_sel_iff pairSrc pairMate hm hH _).1]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_cols, pairC13]
    fin_cases x <;> simp [hsp]
  have hIp : Incl 2 15 (by omega) (by omega) (Finset.univ.image (Prof.properCol pairSrc))
      (Finset.univ.image (Prof.properRow pairSrc)) := by
    unfold Incl winSel
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, winEmb, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow, mem_imgCol, pairSrc_rows, pairSrc_cols, hsp] at hj ⊢ <;>
      fin_cases j <;> simp [Fin.ext_iff, hsp] at hj ⊢
  have hIm : Incl 2 3 (by omega) (by omega)
      ((Finset.univ.image (Prof.properRow pairSrc)).map Fin.revPerm.toEmbedding)
      ((Finset.univ.image (Prof.properCol pairSrc)).map Fin.revPerm.toEmbedding) := by
    unfold Incl winSel
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, winEmb, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow, mem_imgCol, pairSrc_rows, pairSrc_cols, hsp] at hj ⊢ <;>
      fin_cases j <;> simp [Fin.ext_iff, hsp] at hj ⊢
  have main := paired_board_of_incl (m := Prof.span pairSrc) (s := 5) (w := 2) (b := 18) (p := 3)
    (a := 15) (a' := 3) (by rw [hsp]) (by norm_num) (by rw [hsp]) (by norm_num)
    (Prof.isPaddedInverse_properPaddedInverse pairSrc) (Prof.properPadded_zero_notMem pairSrc)
    (Prof.properPadded_last_notMem pairSrc) hH h0H hlH hY pairC13_not_zero pairI23_not_last hc hc
    cM cMT hCF hIF hCT hIT hsum0 hsumb hWs pairSrc_cut3 c15 c18 k3 k3 k6 hIp hIm
  intro x hx
  rw [← rhoRow_congr hW] at hx
  rw [← gram_congr hW]
  exact main x hx

end SkewRestorationClock.Cell
