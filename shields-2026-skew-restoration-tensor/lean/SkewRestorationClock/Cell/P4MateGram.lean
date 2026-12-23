/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/P4MateGram.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairP4W1
import SkewRestorationClock.Cell.CopyTerminal
import SkewRestorationClock.Cell.CompHeights
import SkewRestorationClock.Windows.BordersWinChildCuts

/-!
# The mate side of the `p = 4`, `w = 1` pair, with `p4Src` as the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

For every `ProfileOcc` `O` of the prime `p4F` of span `5` on `p4Src` (`p = 4`, `w = 1`, span `17`;
the only component of span `5` is `[8, 13]`):

* `p4G_childSel`: the selection of every child board is `{1, 2, 4}`, `{1, 2, 4}`;
* `p4G_childCut2`, `p4G_childCut4`: each child board has the cuts at `w + 1 = 2` and at `p = 4`;
* `p4G_boardCuts`: the proper board has the cuts at `2`, `4`, `6`, and its turn at `2`;
* `p4G_terminal`: the initial heads, the multipliers through degree `1`, and the terminal blocks at
  `span - w = 16` of the proper board and of its turn equal those of the child board
  (`terminal_blocks_of_sel`);
* `p4G_hWag`: `hWag` for the cell profile `p4Cell = compProfile p4Src_comp`;
* `p4G_hB`, `p4G_hρ`, `p4G_hT`: letter-freeness for `S ≥ 4`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words SkewRestorationClock.Domino Matrix PowerSeries

theorem p4G_start {f : Lambda} (O : ProfileOcc p4Src f 5) {k : ℕ} (hk : k < O.r) :
    O.a (k + 1) = 8 := by
  have hc := O.flags.comp k hk
  rw [O.e_eq k hk] at hc
  exact p4Src_span5 _ hc

/-- The selection of a child board of the mate `p4Src`. -/
theorem p4G_childSel {f : Lambda} (O : ProfileOcc p4Src f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    CY = {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} ∧
      IY = {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩} := by
  have hs := O.e_eq k hk
  have hst := p4G_start O hk
  have hcols := p4Src_cols
  have hrows := p4Src_rows
  constructor
  · ext ⟨x, hx⟩
    have := h.2.1 x hx
    change (⟨x, hx⟩ ∈ CY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qc (profCols p4Src) O.r O.a) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qc_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hcols, hst]
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · ext ⟨x, hx⟩
    have := h.2.2 x hx
    change (⟨x, hx⟩ ∈ IY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qr (profRows p4Src) O.r O.e) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qr_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hrows]
    rw [hst] at hs ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem p4G_hAt : hAt (profRows p4Src, profCols p4Src) (1 + 1) = 0 ∧
    hAt (profRows p4Src, profCols p4Src) (3 + 1) = 0 ∧
    hAt (profRows p4Src, profCols p4Src) (5 + 1) = 0 ∧
    hAt (profRows p4Src, profCols p4Src) (15 + 1) = 0 ∧
    hAt (profRows p4Src, profCols p4Src) (9 + 1) = 1 ∧
    hAt (profRows p4Src, profCols p4Src) (11 + 1) = 1 := by
  rw [p4Src_rows, p4Src_cols]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem p4G_height (k : ℕ) (hk : k < 17) :
    hAt (profRows p4Src, profCols p4Src) (k + 1) = heightB p4Src.cells k - 1 :=
  hAt_eq_heightB p4Src (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (by rw [p4Src_span]; exact hk)

/-- Each child board of the mate has the cut at `w + 1 = 2`. -/
theorem p4G_childCut2 {f : Lambda} (O : ProfileOcc p4Src f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) : IsCut LY 2 := by
  have hs := O.e_eq k hk
  have hst := p4G_start O hk
  have hc := O.flags.comp k hk
  refine childBoard_isCut_of_height O hk h (by norm_num) (by norm_num) ?_
  have hb : O.e k < Prof.span p4Src := by rw [p4Src_span]; omega
  rw [heightB_compProfile p4Src hc hb (j := 2 - 1) (by omega)]
  obtain ⟨-, -, -, -, h10, -⟩ := p4G_hAt
  have := p4G_height 9 (by norm_num)
  rw [hst]; norm_num; omega

/-- Each child board of the mate has the cut at `p = 4`. -/
theorem p4G_childCut4 {f : Lambda} (O : ProfileOcc p4Src f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) : IsCut LY 4 := by
  have hs := O.e_eq k hk
  have hst := p4G_start O hk
  have hc := O.flags.comp k hk
  refine childBoard_isCut_of_height O hk h (by norm_num) (by norm_num) ?_
  have hb : O.e k < Prof.span p4Src := by rw [p4Src_span]; omega
  rw [heightB_compProfile p4Src hc hb (j := 4 - 1) (by omega)]
  obtain ⟨-, -, -, -, -, h12⟩ := p4G_hAt
  have := p4G_height 11 (by norm_num)
  rw [hst]; norm_num; omega

/-- The proper board of the mate has the cuts at `2`, `4`, `6`, and its turn the cut at `2`. -/
theorem p4G_boardCuts :
    IsCut (Prof.properPaddedInverse p4Src) 2 ∧ IsCut (antiT (Prof.properPaddedInverse p4Src)) 2 ∧
    IsCut (Prof.properPaddedInverse p4Src) 4 ∧ IsCut (Prof.properPaddedInverse p4Src) 6 := by
  obtain ⟨h2, h4, h6, h16, -, -⟩ := p4G_hAt
  have mk : ∀ d k : ℕ, 1 ≤ d → d ≤ 17 → d = k + 1 → hAt (profRows p4Src, profCols p4Src) (k + 1) = 0 →
      IsCut (Prof.properPaddedInverse p4Src) d := by
    intro d k hd1 hd hdk hk0
    subst hdk
    refine isCut_properPadded_generic p4Src hd1 (by rw [p4Src_span]; omega) ?_
    have := p4G_height k (by omega)
    show heightB p4Src.cells k = 1
    omega
  have c16 : IsCut (Prof.properPaddedInverse p4Src) 16 := mk 16 15 (by norm_num) (by norm_num) rfl h16
  refine ⟨mk 2 1 (by norm_num) (by norm_num) rfl h2, isCut_antiT_of _ ?_,
    mk 4 3 (by norm_num) (by norm_num) rfl h4, mk 6 5 (by norm_num) (by norm_num) rfl h6⟩
  have e : Prof.span p4Src + 1 - 2 = 16 := by rw [p4Src_span]
  rw [e]; exact c16

private theorem mem_imgCol' {n : ℕ} (P : Profile n) (x : Fin (Prof.span P + 1)) :
    x ∈ Finset.univ.image (Prof.properCol P) ↔ (x : ℕ) ∈ profCols P := by
  rw [mem_profCols_iff]
  simp [Finset.mem_image, Fin.ext_iff]

private theorem mem_imgRow' {n : ℕ} (P : Profile n) (x : Fin (Prof.span P + 1)) :
    x ∈ Finset.univ.image (Prof.properRow P) ↔ (x : ℕ) ∈ profRows P := by
  rw [mem_profRows_iff]
  simp [Finset.mem_image, Fin.ext_iff]

/-- The four selection facts of the first window, for the proper board of the mate and a child
board `(CY, IY) = ({1, 2, 4}, {1, 2, 4})`. -/
private theorem p4_sel_facts {CY IY : Finset (Fin (5 + 1))} (hC : CY = {1, 2, 4})
    (hI : IY = {1, 2, 4}) (h1 : 1 + 1 ≤ Prof.span p4Src + 1) (h2 : 1 + 1 ≤ 5 + 1) :
    (∀ x : Fin (1 + 1), Fin.castLE h1 x ∈ Finset.univ.image (Prof.properCol p4Src) ↔
      Fin.castLE h2 x ∈ CY) ∧
    (∀ x : Fin (1 + 1), Fin.castLE h1 x ∈ Finset.univ.image (Prof.properRow p4Src) ↔
      Fin.castLE h2 x ∈ IY) ∧
    (∀ x : Fin (1 + 1), Fin.castLE h1 x ∈
        (Finset.univ.image (Prof.properRow p4Src)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE h2 x ∈ IY.map Fin.revPerm.toEmbedding) ∧
    (∀ x : Fin (1 + 1), Fin.castLE h1 x ∈
        (Finset.univ.image (Prof.properCol p4Src)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE h2 x ∈ CY.map Fin.revPerm.toEmbedding) := by
  have hsp : Prof.span p4Src = 17 := p4Src_span
  subst hC hI
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [mem_imgCol']; fin_cases x <;> simp [p4Src_cols]
  · rw [mem_imgRow']; fin_cases x <;> simp [p4Src_rows]
  · rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow']
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p4Src_rows]
    fin_cases x <;> simp [hsp]
  · rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol']
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p4Src_cols]
    fin_cases x <;> simp [hsp]

/-- **The initial heads, the multipliers and the terminal blocks of the mate board and of a child
board agree.**  The terminal window of the mate is `[16, 17]`, `16 = M p = span - w`. -/
theorem p4G_terminal {f : Lambda} (O : ProfileOcc p4Src f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) 0 0 (1 + 1) =
        Operators.blk (projOp 5 LY jtSeries) 0 0 (1 + 1) ∧
      (∀ i, i ≤ 1 → coeff i (boardW 5 LY jtSeries) =
        coeff i (boardW (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)) ∧
      Operators.blk (projOp (Prof.span p4Src) (antiT (Prof.properPaddedInverse p4Src)) jtSeries)
          0 0 (1 + 1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 0 0 (1 + 1) ∧
      Operators.blk (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
          (Prof.span p4Src - 1) (Prof.span p4Src - 1) (1 + 1) =
        Operators.blk (projOp 5 LY jtSeries) 4 4 (1 + 1) ∧
      Operators.blk (projOp (Prof.span p4Src) (antiT (Prof.properPaddedInverse p4Src)) jtSeries)
          (Prof.span p4Src - 1) (Prof.span p4Src - 1) (1 + 1) =
        Operators.blk (projOp 5 (antiT LY) jtSeries) 4 4 (1 + 1) := by
  obtain ⟨e1, e2⟩ := p4G_childSel O hk h
  obtain ⟨cM, cMT, -, -⟩ := p4G_boardCuts
  have hsp : Prof.span p4Src = 17 := p4Src_span
  have h1 : 1 + 1 ≤ Prof.span p4Src + 1 := by rw [hsp]; norm_num
  have h2 : 1 + 1 ≤ 5 + 1 := by norm_num
  obtain ⟨S1, S2, S3, S4⟩ := p4_sel_facts (CY := CY) (IY := IY) (by rw [e1]; rfl)
    (by rw [e2]; rfl) h1 h2
  obtain ⟨h0, hl⟩ := ischild_zero_last O.mate hk h
  exact terminal_blocks_of_sel (p := 4) (w := 1) (by norm_num) (by rw [hsp]; norm_num)
    (Prof.isPaddedInverse_properPaddedInverse p4Src) (Prof.properPadded_zero_notMem p4Src)
    (Prof.properPadded_last_notMem p4Src) cM cMT h.1 h0 hl (p4G_childCut2 O hk h)
    (p4G_childCut4 O hk h) S1 S2 S3 S4

/-- The cell profile of the mate: the profile of the component `[8, 13]`. -/
noncomputable abbrev p4Cell : Profile ((compSet (profCols p4Src) 8 13).card - 1) :=
  compProfile p4Src_comp

theorem p4Cell_span : Prof.span p4Cell = 5 := span_compProfile p4Src_comp

theorem p4Cell_schur : p4Cell.schur = p4F := p4Src_f

private theorem p4Cell_col (x : Fin (Prof.span p4Cell + 1)) :
    x ∈ Finset.univ.image (Prof.properCol p4Cell) ↔
      (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 4 := by
  have h := properCol_iff p4Src_comp x
  have hx : (x : ℕ) < 5 + 1 := by have := x.isLt; have hs := p4Cell_span; omega
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have e : ∀ y, y ∈ profCols p4Src ↔ y = 1 ∨ y = 2 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 8 ∨ y = 9 ∨
      y = 10 ∨ y = 12 ∨ y = 14 ∨ y = 16 := by
    intro y; rw [p4Src_cols]; simp
  rw [h, mem_compSet_iff, e]
  omega

private theorem p4Cell_row (x : Fin (Prof.span p4Cell + 1)) :
    x ∈ Finset.univ.image (Prof.properRow p4Cell) ↔
      (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 4 := by
  have h := properRow_iff p4Src_comp x
  have hx : (x : ℕ) < 5 + 1 := by have := x.isLt; have hs := p4Cell_span; omega
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have e : ∀ y, y ∈ profRows p4Src ↔ y = 1 ∨ y = 2 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 9 ∨ y = 10 ∨
      y = 12 ∨ y = 13 ∨ y = 14 ∨ y = 16 := by
    intro y; rw [p4Src_rows]; simp
  rw [h, mem_compSet_iff, e]
  omega

/-- **A board with the selection `{1, 2, 4}`, `{1, 2, 4}` is the proper padded inverse of the
cell profile.** -/
theorem p4G_eq_cell_of_sel {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    {CY IY : Finset (Fin (5 + 1))} (hY : IsPaddedInverse (mulMat 5 jtSeries) LY CY IY)
    (hC : CY = {1, 2, 4}) (hI : IY = {1, 2, 4}) :
    LY = (p4Cell_span ▸ Prof.properPaddedInverse p4Cell :
      Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) := by
  have key : ∀ (m : ℕ) (hm : Prof.span p4Cell = m)
      (LY : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (CY IY : Finset (Fin (m + 1))),
      IsPaddedInverse (mulMat m jtSeries) LY CY IY →
      (∀ x : Fin (m + 1), x ∈ CY ↔ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 4) →
      (∀ x : Fin (m + 1), x ∈ IY ↔ (x : ℕ) = 1 ∨ (x : ℕ) = 2 ∨ (x : ℕ) = 4) →
      LY = (hm ▸ Prof.properPaddedInverse p4Cell :
        Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) := by
    intro m hm
    subst hm
    intro LY CY IY hLY hC hI
    have hP := Prof.isPaddedInverse_properPaddedInverse p4Cell
    have e1' : CY = Finset.univ.image (Prof.properCol p4Cell) := by
      ext x; rw [hC, p4Cell_col]
    have e2' : IY = Finset.univ.image (Prof.properRow p4Cell) := by
      ext x; rw [hI, p4Cell_row]
    rw [e1', e2'] at hLY
    exact hLY.unique hP
  refine key 5 p4Cell_span LY CY IY hY ?_ ?_
  · intro x; rw [hC]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; rfl
  · intro x; rw [hI]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; rfl

theorem p4G_childBoard_exists (O : ProfileOcc p4Src p4F 5) {k : ℕ} (hk : k < O.r) :
    ∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O.mate k LY CY IY := by
  have hd : MvPolynomial.pderiv (5 : ℕ).toPNat' p4F ∉ Ideal.span {p4F} :=
    (Grid.compSchur_topLetter p4Mate_comp (by norm_num)).2
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel O.mate (by norm_num) hk hd
    (O.mate_occ_eq hk |>.imp fun ε h => h)
  exact ⟨LY, CY, IY, hY, hC, hI⟩

/-- **`hWag` at the pair.**  The multiplier of the proper board of the cell profile agrees through
degree `w = 1` with that of the proper board of the mate. -/
theorem p4G_hWag : ∀ i, i ≤ 1 →
    coeff i (boardW (Prof.span p4Cell) (Prof.properPaddedInverse p4Cell) jtSeries) =
      coeff i (boardW (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) := by
  obtain ⟨O, -⟩ := p4Src_profileOcc
  obtain ⟨LY, CY, IY, h⟩ := p4G_childBoard_exists O O.r_pos
  obtain ⟨e1, e2⟩ := p4G_childSel O O.r_pos h
  have key : ∀ (m : ℕ) (hm : Prof.span p4Cell = m),
      boardW m (hm ▸ Prof.properPaddedInverse p4Cell) jtSeries =
        boardW (Prof.span p4Cell) (Prof.properPaddedInverse p4Cell) jtSeries := by
    intro m hm; subst hm; rfl
  intro i hi
  rw [← key 5 p4Cell_span, ← p4G_eq_cell_of_sel h.1 (by rw [e1]; rfl) (by rw [e2]; rfl)]
  exact (p4G_terminal O O.r_pos h).2.1 i hi

private theorem p4_isCut_top {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    IsCut L (m + 1) := by
  intro k l hk hl
  unfold Operators.ext
  rw [dite_eq_right_iff]
  intro h
  omega

theorem p4G_bal : Bal (valSet (Finset.univ.image (Prof.properRow p4Src)))
    (valSet (Finset.univ.image (Prof.properCol p4Src))) 4 := by
  rw [valSet_image_row, valSet_image_col, p4Src_rows, p4Src_cols]
  unfold Bal below; decide +kernel

theorem p4G_balT :
    Bal (valSet ((Finset.univ.image (Prof.properCol p4Src)).map Fin.revPerm.toEmbedding))
      (valSet ((Finset.univ.image (Prof.properRow p4Src)).map Fin.revPerm.toEmbedding)) 4 := by
  rw [valSet_map_rev_col, valSet_map_rev_row, profRows_rotate, profCols_rotate, p4Src_span,
    p4Src_rows, p4Src_cols]
  unfold Bal below; decide +kernel

/-- **`hB`**: the block `B₁⁺` of the proper board of the mate at `p = 4` is free of every letter
`h_S`, `S ≥ 4`. -/
theorem p4G_hB (S : ℕ+) (hS : 4 ≤ (S : ℕ)) (i j : Fin (1 + 1)) :
    LetterFree S (Operators.blk
      (projOp (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries) 4 4 (1 + 1) i j) :=
  blk_projOp_letterFree (a := 4) (by norm_num) hS
    (Prof.isPaddedInverse_properPaddedInverse p4Src) (Prof.properPadded_zero_notMem p4Src)
    (by norm_num) (by rw [p4Src_span]; norm_num) p4G_bal (by rw [p4Src_span]; norm_num)
    p4G_boardCuts.2.2.1 p4G_boardCuts.2.2.2 i j

/-- **`hρ`**: the ratios `ρ_j / ρ_w` of the multiplier of the mate board are free of `h_S`,
`S ≥ 4`. -/
theorem p4G_hρ (S : ℕ+) (hS : 4 ≤ (S : ℕ)) (j : Fin (1 + 1)) :
    LetterFree S (rhoRow 1 (boardW (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
        j / rhoRow 1 (boardW (Prof.span p4Src) (Prof.properPaddedInverse p4Src) jtSeries)
          (Fin.last 1)) :=
  rho_ratio_letterFree_of_bal (p := 4) (by norm_num) hS
    (Prof.isPaddedInverse_properPaddedInverse p4Src) (Prof.properPadded_zero_notMem p4Src)
    (Prof.properPadded_last_notMem p4Src) (by norm_num) (by rw [p4Src_span]; norm_num)
    p4G_bal p4G_balT j

/-- **`hT`**: the terminal heads of end heads whose blocks are those of a cell board with the
selection `{1, 2, 4}`, `{1, 2, 4}` and the cuts at `2` and `4` are free of every letter `h_S`,
`S ≥ 4`. -/
theorem p4G_hT (S : ℕ+) (hS : 4 ≤ (S : ℕ))
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hY : IsPaddedInverse (mulMat 5 jtSeries) LY CY IY)
    (hC : CY = {1, 2, 4}) (hI : IY = {1, 2, 4}) (hc2 : IsCut LY 2) (hc4 : IsCut LY 4)
    {W : LambdaField⟦X⟧} (E : EndHeads LambdaField 1 W)
    (hT1 : E.T 1 = Operators.blk (projOp 5 LY jtSeries) 4 4 (1 + 1))
    (hT2 : E.T (-1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 4 4 (1 + 1))
    (τ : ℤˣ) (i k : Fin (1 + 1)) : LetterFree S (E.T τ i k) := by
  have h0 : (0 : Fin (5 + 1)) ∉ CY := by rw [hC]; decide
  have hl : Fin.last 5 ∉ IY := by rw [hI]; decide
  have hb : Bal (valSet IY) (valSet CY) 4 := by
    rw [hC, hI]; unfold Bal below valSet; decide +kernel
  have hbT : Bal (valSet (CY.map Fin.revPerm.toEmbedding))
      (valSet (IY.map Fin.revPerm.toEmbedding)) 4 := by
    rw [hC, hI]; unfold Bal below valSet; decide +kernel
  exact endHeads_T_letterFree (p := 4) (a := 4) (by norm_num) hS hY h0 hl (by norm_num)
    (by norm_num) hb hbT (by norm_num) hc4 (p4_isCut_top LY)
    (isCut_antiT_of LY (by simpa using hc2)) (p4_isCut_top _) E hT1 hT2 τ i k

end SkewRestorationClock.Cell
