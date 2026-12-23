/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20MateGram.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Schur
import SkewRestorationClock.Cell.CompHeights
import SkewRestorationClock.Cell.CopyHmate
import SkewRestorationClock.Cell.CopyLetterFree
import SkewRestorationClock.Cell.SourceEnd
import SkewRestorationClock.Windows.BordersWinChildCuts

/-!
# The multipliers of the mate boards of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

For every `ProfileOcc` `O` of the prime `pairF` of span `5` on `pairMate` (`p = 3`, `w = 2`,
span `20`):

* `pairG_childSel`: the selection of every child board is `{1, 3}`, `{2, 3}`;
* `pairG_window_heads`: the initial head and the multiplier `W` through degree `2` of the proper
  board of the mate agree with those of every child board (the first windows agree, the boards
  and their turns have the cut at `3`);
* `pairG_child_eq_cell`: every child board is the proper padded inverse of the cell profile
  `pairCell = compProfile pairMate_comp1`;
* `pairG_hWag`: the multiplier of the proper board of `pairCell` agrees through degree `2` with
  that of the proper board of the mate.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

theorem pairG_start {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r) :
    O.a (k + 1) = 6 ∨ O.a (k + 1) = 12 := by
  have hc := O.flags.comp k hk
  rw [O.e_eq k hk] at hc
  exact pairMate_span5 _ hc

/-- The selection of a child board of the mate. -/
theorem pairG_childSel {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    CY = {⟨1, by omega⟩, ⟨3, by omega⟩} ∧ IY = {⟨2, by omega⟩, ⟨3, by omega⟩} := by
  have hs := O.e_eq k hk
  have hst := pairG_start O hk
  have hcols := pairMate_cols
  have hrows := pairMate_rows
  constructor
  · ext ⟨x, hx⟩
    have := h.2.1 x hx
    change (⟨x, hx⟩ ∈ CY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qc (profCols pairMate) O.r O.a) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qc_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hcols]
    rcases hst with h6 | h12
    · rw [h6]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · rw [h12]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · ext ⟨x, hx⟩
    have := h.2.2 x hx
    change (⟨x, hx⟩ ∈ IY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qr (profRows pairMate) O.r O.e) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qr_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hrows]
    rcases hst with h6 | h12
    · rw [h6] at hs ⊢; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · rw [h12] at hs ⊢; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem pairG_hAt : hAt (profRows pairMate, profCols pairMate) (2 + 1) = 0 ∧
    hAt (profRows pairMate, profCols pairMate) (8 + 1) = 1 ∧
    hAt (profRows pairMate, profCols pairMate) (14 + 1) = 1 ∧
    hAt (profRows pairMate, profCols pairMate) (17 + 1) = 0 := by
  rw [pairMate_rows, pairMate_cols]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem pairG_height (k : ℕ) (hk : k < 20) :
    hAt (profRows pairMate, profCols pairMate) (k + 1) = heightB pairMate.cells k - 1 :=
  hAt_eq_heightB pairMate (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (by rw [pairMate_span]; exact hk)

/-- Each child board of the mate has the cut at `3 = w + 1 = p`. -/
theorem pairG_childCuts {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) : IsCut LY 3 := by
  have hs := O.e_eq k hk
  have hst := pairG_start O hk
  have hc := O.flags.comp k hk
  refine childBoard_isCut_of_height O hk h (by norm_num) (by norm_num) ?_
  have hb : O.e k < Prof.span pairMate := by rw [pairMate_span]; omega
  rw [heightB_compProfile pairMate hc hb (j := 3 - 1) (by omega)]
  obtain ⟨-, h9, h15, -⟩ := pairG_hAt
  rcases hst with h6 | h12
  · have := pairG_height 8 (by norm_num)
    rw [h6]; norm_num; omega
  · have := pairG_height 14 (by norm_num)
    rw [h12]; norm_num; omega

/-- The proper board of the mate has the cut at `3`, and its turn has the cut at `3`. -/
theorem pairG_boardCuts :
    IsCut (Prof.properPaddedInverse pairMate) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse pairMate)) 3 := by
  obtain ⟨h3, -, -, h18⟩ := pairG_hAt
  have c3 : IsCut (Prof.properPaddedInverse pairMate) 3 := by
    refine isCut_properPadded_generic pairMate (by norm_num) (by rw [pairMate_span]; norm_num) ?_
    have := pairG_height 2 (by norm_num)
    show heightB pairMate.cells 2 = 1
    omega
  have c18 : IsCut (Prof.properPaddedInverse pairMate) 18 := by
    refine isCut_properPadded_generic pairMate (by norm_num) (by rw [pairMate_span]; norm_num) ?_
    have := pairG_height 17 (by norm_num)
    show heightB pairMate.cells 17 = 1
    omega
  refine ⟨c3, isCut_antiT_of _ ?_⟩
  have e : Prof.span pairMate + 1 - 3 = 18 := by rw [pairMate_span]
  rw [e]; exact c18

private theorem mem_imgCol' {n : ℕ} (P : Profile n) (x : Fin (Prof.span P + 1)) :
    x ∈ Finset.univ.image (Prof.properCol P) ↔ (x : ℕ) ∈ profCols P := by
  rw [mem_profCols_iff]
  simp [Finset.mem_image, Fin.ext_iff]

private theorem mem_imgRow' {n : ℕ} (P : Profile n) (x : Fin (Prof.span P + 1)) :
    x ∈ Finset.univ.image (Prof.properRow P) ↔ (x : ℕ) ∈ profRows P := by
  rw [mem_profRows_iff]
  simp [Finset.mem_image, Fin.ext_iff]

/-- **The first windows of the mate board and of a child board agree.**  The initial heads of the
proper board of the mate and of any child board of an occurrence agree, and so do the multipliers
`W` through degree `w = 2`. -/
theorem pairG_window_heads {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        0 0 (2 + 1) = Operators.blk (projOp 5 LY jtSeries) 0 0 (2 + 1) ∧
      ∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) =
        coeff i (boardW (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) := by
  obtain ⟨e1, e2⟩ := pairG_childSel O hk h
  obtain ⟨c3, cT3⟩ := pairG_boardCuts
  have hsp : Prof.span pairMate = 20 := pairMate_span
  refine window_heads_of_sel (p := 3) (w := 2) (by norm_num) (by rw [hsp]; norm_num)
    (Prof.isPaddedInverse_properPaddedInverse pairMate) (Prof.properPadded_zero_notMem pairMate)
    h.1 (ischild_zero_last O.mate hk h).1 (pairG_childCuts O hk h) (pairG_childCuts O hk h)
    c3 cT3 ?_ ?_ ?_ ?_
  · intro x
    rw [mem_imgCol', e1]
    fin_cases x <;> simp [pairMate_cols]
  · intro x
    rw [mem_imgRow', e2]
    fin_cases x <;> simp [pairMate_rows]
  · intro x
    rw [e2, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow']
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_rows]
    fin_cases x <;> simp [hsp]
  · intro x
    rw [e1, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol']
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_cols]
    fin_cases x <;> simp [hsp]

/-- The cell profile of the mate: the profile of the component `[6, 11]`. -/
noncomputable abbrev pairCell : Profile ((compSet (profCols pairMate) 6 11).card - 1) :=
  compProfile pairMate_comp1

theorem pairCell_span : Prof.span pairCell = 5 := span_compProfile pairMate_comp1

theorem pairCell_schur : pairCell.schur = pairF := rfl

private theorem pairCell_col (x : Fin (Prof.span pairCell + 1)) :
    x ∈ Finset.univ.image (Prof.properCol pairCell) ↔ (x : ℕ) = 1 ∨ (x : ℕ) = 3 := by
  have h := properCol_iff pairMate_comp1 x
  have hx : (x : ℕ) < 5 + 1 := by have := x.isLt; have hs := pairCell_span; omega
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have e : ∀ y, y ∈ profCols pairMate ↔ y = 1 ∨ y = 3 ∨ y = 6 ∨ y = 7 ∨ y = 9 ∨ y = 12 ∨ y = 13 ∨
      y = 15 ∨ y = 18 := by
    intro y; rw [pairMate_cols]; simp
  rw [h, mem_compSet_iff, e]
  omega

private theorem pairCell_row (x : Fin (Prof.span pairCell + 1)) :
    x ∈ Finset.univ.image (Prof.properRow pairCell) ↔ (x : ℕ) = 2 ∨ (x : ℕ) = 3 := by
  have h := properRow_iff pairMate_comp1 x
  have hx : (x : ℕ) < 5 + 1 := by have := x.isLt; have hs := pairCell_span; omega
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have e : ∀ y, y ∈ profRows pairMate ↔ y = 2 ∨ y = 5 ∨ y = 8 ∨ y = 9 ∨ y = 11 ∨ y = 14 ∨ y = 15 ∨
      y = 17 ∨ y = 18 := by
    intro y; rw [pairMate_rows]; simp
  rw [h, mem_compSet_iff, e]
  omega

/-- **A board with the selection `{1, 3}`, `{2, 3}` is the proper padded inverse of the cell
profile.**  This applies to the child boards of the occurrences of the mate and of the source. -/
theorem pairG_eq_cell_of_sel {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    {CY IY : Finset (Fin (5 + 1))} (hY : IsPaddedInverse (mulMat 5 jtSeries) LY CY IY)
    (hC : CY = {1, 3}) (hI : IY = {2, 3}) :
    LY = (pairCell_span ▸ Prof.properPaddedInverse pairCell :
      Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) := by
  have key : ∀ (m : ℕ) (hm : Prof.span pairCell = m)
      (LY : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (CY IY : Finset (Fin (m + 1))),
      IsPaddedInverse (mulMat m jtSeries) LY CY IY →
      (∀ x : Fin (m + 1), x ∈ CY ↔ (x : ℕ) = 1 ∨ (x : ℕ) = 3) →
      (∀ x : Fin (m + 1), x ∈ IY ↔ (x : ℕ) = 2 ∨ (x : ℕ) = 3) →
      LY = (hm ▸ Prof.properPaddedInverse pairCell :
        Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) := by
    intro m hm
    subst hm
    intro LY CY IY hLY hC hI
    have hP := Prof.isPaddedInverse_properPaddedInverse pairCell
    have e1' : CY = Finset.univ.image (Prof.properCol pairCell) := by
      ext x; rw [hC, pairCell_col]
    have e2' : IY = Finset.univ.image (Prof.properRow pairCell) := by
      ext x; rw [hI, pairCell_row]
    rw [e1', e2'] at hLY
    exact hLY.unique hP
  refine key 5 pairCell_span LY CY IY hY ?_ ?_
  · intro x; rw [hC]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; rfl
  · intro x; rw [hI]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; rfl

/-- **Every child board of an occurrence of the mate is the proper padded inverse of the cell
profile.** -/
theorem pairG_child_eq_cell {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    LY = (pairCell_span ▸ Prof.properPaddedInverse pairCell :
      Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) := by
  obtain ⟨e1, e2⟩ := pairG_childSel O hk h
  exact pairG_eq_cell_of_sel h.1 (by rw [e1]; rfl) (by rw [e2]; rfl)

/-- A child board of the first occurrence of `pairF` in the mate. -/
theorem pairG_childBoard_exists (O : ProfileOcc pairMate pairF 5) {k : ℕ} (hk : k < O.r) :
    ∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O.mate k LY CY IY := by
  have hd : MvPolynomial.pderiv (5 : ℕ).toPNat' pairF ∉ Ideal.span {pairF} :=
    (Grid.compSchur_topLetter pairMate_comp1 (by norm_num)).2
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel O.mate (by norm_num) hk hd
    (O.mate_occ_eq hk |>.imp fun ε h => h)
  exact ⟨LY, CY, IY, hY, hC, hI⟩

/-- **`hWag` at the pair.**  The multiplier of the proper board of the cell profile agrees through
degree `w = 2` with that of the proper board of the mate. -/
theorem pairG_hWag : ∀ i, i ≤ 2 →
    coeff i (boardW (Prof.span pairCell) (Prof.properPaddedInverse pairCell) jtSeries) =
      coeff i (boardW (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) := by
  obtain ⟨O, -⟩ := pairMate_profileOcc
  obtain ⟨LY, CY, IY, h⟩ := pairG_childBoard_exists O O.r_pos
  have key : ∀ (m : ℕ) (hm : Prof.span pairCell = m),
      boardW m (hm ▸ Prof.properPaddedInverse pairCell) jtSeries =
        boardW (Prof.span pairCell) (Prof.properPaddedInverse pairCell) jtSeries := by
    intro m hm; subst hm; rfl
  intro i hi
  rw [← key 5 pairCell_span, ← pairG_child_eq_cell O O.r_pos h]
  exact (pairG_window_heads O O.r_pos h).2 i hi

/-- The proper board of the mate has the cut at `6 = p + w + 1`. -/
theorem pairG_cut6 : IsCut (Prof.properPaddedInverse pairMate) 6 := by
  refine isCut_properPadded_generic pairMate (by norm_num) (by rw [pairMate_span]; norm_num) ?_
  have := pairG_height 5 (by norm_num)
  have h6 : hAt (profRows pairMate, profCols pairMate) (5 + 1) = 0 := by
    rw [pairMate_rows, pairMate_cols]; decide +kernel
  show heightB pairMate.cells 5 = 1
  omega

theorem pairG_bal : Bal (valSet (Finset.univ.image (Prof.properRow pairMate)))
    (valSet (Finset.univ.image (Prof.properCol pairMate))) 3 := by
  rw [valSet_image_row, valSet_image_col, pairMate_rows, pairMate_cols]
  unfold Bal below; decide +kernel

theorem pairG_balT :
    Bal (valSet ((Finset.univ.image (Prof.properCol pairMate)).map Fin.revPerm.toEmbedding))
      (valSet ((Finset.univ.image (Prof.properRow pairMate)).map Fin.revPerm.toEmbedding)) 3 := by
  rw [valSet_map_rev_col, valSet_map_rev_row, profRows_rotate, profCols_rotate, pairMate_span,
    pairMate_rows, pairMate_cols]
  unfold Bal below; decide +kernel

/-- **`hB`**: the block `B₁⁺` of the proper board of the mate at `p = 3` is free of every letter
`h_S`, `S ≥ 3`. -/
theorem pairG_hB (S : ℕ+) (hS : 3 ≤ (S : ℕ)) (i j : Fin (2 + 1)) :
    LetterFree S (Operators.blk
      (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 3 3 (2 + 1) i j) :=
  blk_projOp_letterFree (a := 3) (by norm_num) hS
    (Prof.isPaddedInverse_properPaddedInverse pairMate) (Prof.properPadded_zero_notMem pairMate)
    (by norm_num) (by rw [pairMate_span]; norm_num) pairG_bal (by rw [pairMate_span]; norm_num)
    pairG_boardCuts.1 pairG_cut6 i j

/-- **`hρ`**: the ratios `ρ_j / ρ_w` of the multiplier of the mate board are free of `h_S`,
`S ≥ 3`. -/
theorem pairG_hρ (S : ℕ+) (hS : 3 ≤ (S : ℕ)) (j : Fin (2 + 1)) :
    LetterFree S (rhoRow 2 (boardW (Prof.span pairMate) (Prof.properPaddedInverse pairMate)
        jtSeries) j /
      rhoRow 2 (boardW (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        (Fin.last 2)) :=
  rho_ratio_letterFree_of_bal (p := 3) (by norm_num) hS
    (Prof.isPaddedInverse_properPaddedInverse pairMate) (Prof.properPadded_zero_notMem pairMate)
    (Prof.properPadded_last_notMem pairMate) (by norm_num) (by rw [pairMate_span]; norm_num)
    pairG_bal pairG_balT j

private theorem isCut_top' {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    IsCut L (m + 1) := by
  intro k l hk hl
  unfold Operators.ext
  rw [dite_eq_right_iff]
  intro h
  omega

/-- **`hT`**: the terminal heads of end heads whose blocks are those of a cell board with the
selection `{1, 3}`, `{2, 3}` and the cut at `3` are free of every letter `h_S`, `S ≥ 3`.  This holds
for the child boards of the occurrences of the source and of the mate. -/
theorem pairG_hT (S : ℕ+) (hS : 3 ≤ (S : ℕ))
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hY : IsPaddedInverse (mulMat 5 jtSeries) LY CY IY)
    (hC : CY = {1, 3}) (hI : IY = {2, 3})
    (hc : IsCut LY 3) {W : LambdaField⟦X⟧} (E : EndHeads LambdaField 2 W)
    (hT1 : E.T 1 = Operators.blk (projOp 5 LY jtSeries) 3 3 (2 + 1))
    (hT2 : E.T (-1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 3 3 (2 + 1))
    (τ : ℤˣ) (i k : Fin (2 + 1)) : LetterFree S (E.T τ i k) := by
  have h0 : (0 : Fin (5 + 1)) ∉ CY := by rw [hC]; decide
  have hl : Fin.last 5 ∉ IY := by rw [hI]; decide
  have hb : Bal (valSet IY) (valSet CY) 3 := by
    rw [hC, hI]; unfold Bal below valSet; decide +kernel
  have hbT : Bal (valSet (CY.map Fin.revPerm.toEmbedding))
      (valSet (IY.map Fin.revPerm.toEmbedding)) 3 := by
    rw [hC, hI]; unfold Bal below valSet; decide +kernel
  exact endHeads_T_letterFree (p := 3) (a := 3) (by norm_num) hS hY h0 hl (by norm_num)
    (by norm_num) hb hbT (by norm_num) hc (isCut_top' LY)
    (isCut_antiT_of LY (by simpa using hc)) (isCut_top' _) E hT1 hT2 τ i k

private theorem map_rev_rev {n : ℕ} (S : Finset (Fin n)) :
    (S.map Fin.revPerm.toEmbedding).map Fin.revPerm.toEmbedding = S := by
  ext x
  have e : ∀ y : Fin n, Fin.revPerm (Fin.revPerm y) = y := fun y => Fin.rev_rev y
  simp only [Finset.mem_map_equiv, Fin.revPerm_symm, e]

/-- The four selection facts of the first window, for the proper board of the mate and a child
board `(CY, IY) = ({1, 3}, {2, 3})`. -/
private theorem sel_facts {CY IY : Finset (Fin (5 + 1))} (hC : CY = {1, 3}) (hI : IY = {2, 3})
    (h1 : 2 + 1 ≤ Prof.span pairMate + 1) (h2 : 2 + 1 ≤ 5 + 1) :
    (∀ x : Fin (2 + 1), Fin.castLE h1 x ∈ Finset.univ.image (Prof.properCol pairMate) ↔
      Fin.castLE h2 x ∈ CY) ∧
    (∀ x : Fin (2 + 1), Fin.castLE h1 x ∈ Finset.univ.image (Prof.properRow pairMate) ↔
      Fin.castLE h2 x ∈ IY) ∧
    (∀ x : Fin (2 + 1), Fin.castLE h1 x ∈
        (Finset.univ.image (Prof.properRow pairMate)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE h2 x ∈ IY.map Fin.revPerm.toEmbedding) ∧
    (∀ x : Fin (2 + 1), Fin.castLE h1 x ∈
        (Finset.univ.image (Prof.properCol pairMate)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE h2 x ∈ CY.map Fin.revPerm.toEmbedding) := by
  have hsp : Prof.span pairMate = 20 := pairMate_span
  subst hC hI
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [mem_imgCol']; fin_cases x <;> simp [pairMate_cols]
  · rw [mem_imgRow']; fin_cases x <;> simp [pairMate_rows]
  · rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow']
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_rows]
    fin_cases x <;> simp [hsp]
  · rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol']
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, pairMate_cols]
    fin_cases x <;> simp [hsp]

/-- The initial heads of the turned proper board of the mate and of a turned child board agree. -/
theorem pairG_window_heads_turn {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span pairMate) (antiT (Prof.properPaddedInverse pairMate))
        jtSeries) 0 0 (2 + 1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 0 0 (2 + 1) := by
  obtain ⟨e1, e2⟩ := pairG_childSel O hk h
  obtain ⟨c3, cT3⟩ := pairG_boardCuts
  have hsp : Prof.span pairMate = 20 := pairMate_span
  have h1 : 2 + 1 ≤ Prof.span pairMate + 1 := by rw [hsp]; norm_num
  have h2 : 2 + 1 ≤ 5 + 1 := by norm_num
  obtain ⟨S1, S2, S3, S4⟩ := sel_facts (CY := CY) (IY := IY) (by rw [e1]; rfl) (by rw [e2]; rfl) h1 h2
  have hcY := pairG_childCuts O hk h
  have hcYT : IsCut (antiT LY) 3 := isCut_antiT_of LY (by simpa using hcY)
  have hY := h.2.1
  refine (window_heads_of_sel (p := 3) (w := 2) (by norm_num) (by rw [hsp]; norm_num)
    (isPaddedInverse_antiT (Prof.isPaddedInverse_properPaddedInverse pairMate))
    ?_ (isPaddedInverse_antiT h.1) ?_ hcYT hcYT cT3 ?_ S3 S4 ?_ ?_).1
  · intro hm
    rw [mem_map_rev] at hm
    exact Prof.properPadded_last_notMem pairMate (by simpa using hm)
  · intro hm
    rw [mem_map_rev] at hm
    exact (ischild_zero_last O.mate hk h).2 (by simpa using hm)
  · rw [Operators.antiT_antiT]; exact c3
  · intro x
    rw [map_rev_rev, map_rev_rev]; exact (S1 x)
  · intro x
    rw [map_rev_rev, map_rev_rev]; exact (S2 x)

private theorem pairG_units :
    constantCoeff (unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) ≠ 0 ∧
    constantCoeff (unitU (Prof.span pairMate) (antiT (Prof.properPaddedInverse pairMate))
      jtSeries) ≠ 0 := by
  have hY := Prof.isPaddedInverse_properPaddedInverse pairMate
  have hY' := isPaddedInverse_antiT hY
  refine ⟨?_, ?_⟩
  · rw [Domino.constantCoeff_unitU hY (Prof.properPadded_zero_notMem pairMate)]
    exact one_ne_zero
  · rw [Domino.constantCoeff_unitU hY' (by
      intro hm
      rw [mem_map_rev, Fin.rev_zero] at hm
      exact Prof.properPadded_last_notMem pairMate hm)]
    exact one_ne_zero

/-- **The terminal block of the turned proper board of the mate** at `M p = 18` is the terminal
block of the turned child board at `p`, as matrices. -/
theorem pairG_T_minus {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span pairMate) (antiT (Prof.properPaddedInverse pairMate))
        jtSeries) 18 18 (2 + 1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 3 3 (2 + 1) := by
  obtain ⟨c3, cT3⟩ := pairG_boardCuts
  have hsp : Prof.span pairMate = 20 := pairMate_span
  obtain ⟨hU, hU'⟩ := pairG_units
  have hcY := pairG_childCuts O hk h
  obtain ⟨h0, hl⟩ := ischild_zero_last O.mate hk h
  have key := blk_projOp_antiT_adj (w := 2) (a := 0) (a' := 18) (by rw [hsp])
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using c3)
    (isCut_antiT_of _ (by
      have e : Prof.span pairMate + 1 - 18 = 3 := by rw [hsp]
      rw [e]; exact c3))
    (by
      have e : 18 + (2 + 1) = Prof.span pairMate + 1 := by rw [hsp]
      rw [e]; exact isCut_top' _) hU hU'
  have hb : jtSeries * unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries *
      unitU (Prof.span pairMate) (antiT (Prof.properPaddedInverse pairMate)) jtSeries =
      boardW (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries := by
    unfold boardW wOf; ring
  rw [key, hb, child_turn_head (by norm_num) h.1 h0 hl hcY hcY,
    gram_congr (fun n hn => ((pairG_window_heads O hk h).2 n hn).symm),
    (pairG_window_heads O hk h).1]

/-- **The terminal block of the proper board of the mate** at `M p = 18` is the terminal block
of the child board at `p`, as matrices. -/
theorem pairG_T_plus {f : Lambda} (O : ProfileOcc pairMate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries)
        18 18 (2 + 1) = Operators.blk (projOp 5 LY jtSeries) 3 3 (2 + 1) := by
  obtain ⟨c3, cT3⟩ := pairG_boardCuts
  have hsp : Prof.span pairMate = 20 := pairMate_span
  obtain ⟨hU, hU'⟩ := pairG_units
  have hcY := pairG_childCuts O hk h
  have hcYT : IsCut (antiT LY) 3 := isCut_antiT_of LY (by simpa using hcY)
  obtain ⟨h0, hl⟩ := ischild_zero_last O.mate hk h
  have key := blk_projOp_antiT_adj (w := 2) (a := 0) (a' := 18)
    (L := antiT (Prof.properPaddedInverse pairMate)) (by rw [hsp])
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using cT3)
    (isCut_antiT_of _ (by
      have e : Prof.span pairMate + 1 - 18 = 3 := by rw [hsp]
      rw [e]; exact cT3))
    (by
      have e : 18 + (2 + 1) = Prof.span pairMate + 1 := by rw [hsp]
      rw [e]; exact isCut_top' _) hU' (by rw [Operators.antiT_antiT]; exact hU)
  rw [Operators.antiT_antiT] at key
  have hb : jtSeries * unitU (Prof.span pairMate) (antiT (Prof.properPaddedInverse pairMate))
      jtSeries * unitU (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries =
      boardW (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries := by
    unfold boardW wOf; ring
  have hbY : boardW 5 (antiT LY) jtSeries = boardW 5 LY jtSeries := by
    unfold boardW wOf; rw [Operators.antiT_antiT]; ring
  have hY' := isPaddedInverse_antiT h.1
  have hct := child_turn_head (LY := antiT LY) (by norm_num) hY'
    (by intro hm; rw [mem_map_rev, Fin.rev_zero] at hm; exact hl hm)
    (by intro hm; rw [mem_map_rev, Fin.rev_last] at hm; exact h0 hm) hcYT hcYT
  rw [Operators.antiT_antiT, hbY] at hct
  rw [key, hb, hct, gram_congr (fun n hn => ((pairG_window_heads O hk h).2 n hn).symm),
    pairG_window_heads_turn O hk h]

end SkewRestorationClock.Cell
