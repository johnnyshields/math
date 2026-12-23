/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20RotMateGram.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairN20bOcc
import SkewRestorationClock.Cell.B20RotFlags
import SkewRestorationClock.Cell.CompHeights
import SkewRestorationClock.Cell.CopyHmate
import SkewRestorationClock.Cell.CopyLetterFree
import SkewRestorationClock.Cell.SourceEnd
import SkewRestorationClock.Windows.BordersWinChildCuts

/-!
# The multipliers of the half-turned mate board of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`, the read `σ = -1`).

For every `ProfileOcc` `O` of span `5` on the half-turned mate `b20MateR = b20Mate.rotate`
(`p = 3`, `w = 2`, span `20`, first opening `6`, cell `[6, 11]`):

* `b20RG_childSel`: the selection of every child board is `{2, 3}`, `{2, 4}`;
* `b20RG_window_heads`: the initial head and the multiplier `W` through degree `2` of the proper
  board of the mate agree with those of every child board (the first windows agree, the boards
  and their turns have the cut at `3`);
* `b20RG_child_eq_cell`: every child board is the proper padded inverse of the cell profile
  `b20RCell = compProfile b20MateR_comp`;
* `b20RG_hWag`: the multiplier of the proper board of `b20RCell` agrees through degree `2` with
  that of the proper board of the mate;
* `b20RG_terminal_witness`: the terminal-block statements `b20RG_T_plus`, `b20RG_T_minus` are
  instantiated at the occurrence of `b20R_setting`, so their hypotheses are met.

The Schur function of `b20RCell` is not identified with `pairF` here: the cell `[6, 11]` of the
half-turn is not the half-turn of the cell `[9, 14]`.  The prime enters through `b20R_setting`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

theorem b20RG_start {f : Lambda} (O : ProfileOcc b20MateR f 5) {k : ℕ} (hk : k < O.r) :
    O.a (k + 1) = 6 := by
  have hc := O.flags.comp k hk
  rw [O.e_eq k hk] at hc
  exact b20MateR_span5 _ hc

/-- The selection of a child board of the mate. -/
theorem b20RG_childSel {f : Lambda} (O : ProfileOcc b20MateR f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    CY = {⟨2, by omega⟩, ⟨3, by omega⟩} ∧ IY = {⟨2, by omega⟩, ⟨4, by omega⟩} := by
  have hs := O.e_eq k hk
  have hst := b20RG_start O hk
  have hcols := b20MateR_cols
  have hrows := b20MateR_rows
  constructor
  · ext ⟨x, hx⟩
    have := h.2.1 x hx
    change (⟨x, hx⟩ ∈ CY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qc (profCols b20MateR) O.r O.a) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qc_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hcols]
    rw [hst]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · ext ⟨x, hx⟩
    have := h.2.2 x hx
    change (⟨x, hx⟩ ∈ IY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qr (profRows b20MateR) O.r O.e) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qr_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hrows]
    rw [hst] at hs ⊢; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

theorem b20RG_hAt : hAt (profRows b20MateR, profCols b20MateR) (2 + 1) = 0 ∧
    hAt (profRows b20MateR, profCols b20MateR) (8 + 1) = 1 ∧
    hAt (profRows b20MateR, profCols b20MateR) (8 + 1) = 1 ∧
    hAt (profRows b20MateR, profCols b20MateR) (17 + 1) = 0 := by
  rw [b20MateR_rows, b20MateR_cols]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem b20RG_height (k : ℕ) (hk : k < 20) :
    hAt (profRows b20MateR, profCols b20MateR) (k + 1) = heightB b20MateR.cells k - 1 :=
  hAt_eq_heightB b20MateR (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (by rw [b20MateR_span]; exact hk)

/-- Each child board of the mate has the cut at `3 = w + 1 = p`. -/
theorem b20RG_childCuts {f : Lambda} (O : ProfileOcc b20MateR f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) : IsCut LY 3 := by
  have hs := O.e_eq k hk
  have hst := b20RG_start O hk
  have hc := O.flags.comp k hk
  refine childBoard_isCut_of_height O hk h (by norm_num) (by norm_num) ?_
  have hb : O.e k < Prof.span b20MateR := by rw [b20MateR_span]; omega
  rw [heightB_compProfile b20MateR hc hb (j := 3 - 1) (by omega)]
  obtain ⟨-, h12, -, -⟩ := b20RG_hAt
  have := b20RG_height 8 (by norm_num)
  rw [hst]; norm_num; omega

/-- The proper board of the mate has the cut at `3`, and its turn has the cut at `3`. -/
theorem b20RG_boardCuts :
    IsCut (Prof.properPaddedInverse b20MateR) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse b20MateR)) 3 := by
  obtain ⟨h3, -, -, h18⟩ := b20RG_hAt
  have c3 : IsCut (Prof.properPaddedInverse b20MateR) 3 := by
    refine isCut_properPadded_generic b20MateR (by norm_num) (by rw [b20MateR_span]; norm_num) ?_
    have := b20RG_height 2 (by norm_num)
    show heightB b20MateR.cells 2 = 1
    omega
  have c18 : IsCut (Prof.properPaddedInverse b20MateR) 18 := by
    refine isCut_properPadded_generic b20MateR (by norm_num) (by rw [b20MateR_span]; norm_num) ?_
    have := b20RG_height 17 (by norm_num)
    show heightB b20MateR.cells 17 = 1
    omega
  refine ⟨c3, isCut_antiT_of _ ?_⟩
  have e : Prof.span b20MateR + 1 - 3 = 18 := by rw [b20MateR_span]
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
theorem b20RG_window_heads {f : Lambda} (O : ProfileOcc b20MateR f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries)
        0 0 (2 + 1) = Operators.blk (projOp 5 LY jtSeries) 0 0 (2 + 1) ∧
      ∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) =
        coeff i (boardW (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) := by
  obtain ⟨e1, e2⟩ := b20RG_childSel O hk h
  obtain ⟨c3, cT3⟩ := b20RG_boardCuts
  have hsp : Prof.span b20MateR = 20 := b20MateR_span
  refine window_heads_of_sel (p := 3) (w := 2) (by norm_num) (by rw [hsp]; norm_num)
    (Prof.isPaddedInverse_properPaddedInverse b20MateR) (Prof.properPadded_zero_notMem b20MateR)
    h.1 (ischild_zero_last O.mate hk h).1 (b20RG_childCuts O hk h) (b20RG_childCuts O hk h)
    c3 cT3 ?_ ?_ ?_ ?_
  · intro x
    rw [mem_imgCol', e1]
    fin_cases x <;> simp [b20MateR_cols]
  · intro x
    rw [mem_imgRow', e2]
    fin_cases x <;> simp [b20MateR_rows]
  · intro x
    rw [e2, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow']
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, b20MateR_rows]
    fin_cases x <;> simp [hsp]
  · intro x
    rw [e1, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol']
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, b20MateR_cols]
    fin_cases x <;> simp [hsp]

/-- The cell profile of the half-turned mate: the profile of the component `[6, 11]`. -/
noncomputable abbrev b20RCell : Profile ((compSet (profCols b20MateR) 6 11).card - 1) :=
  compProfile b20MateR_comp

theorem b20RCell_span : Prof.span b20RCell = 5 := by
  have := span_compProfile b20MateR_comp
  simpa using this

private theorem b20RCell_col (x : Fin (Prof.span b20RCell + 1)) :
    x ∈ Finset.univ.image (Prof.properCol b20RCell) ↔ (x : ℕ) = 2 ∨ (x : ℕ) = 3 := by
  have h := properCol_iff b20MateR_comp x
  have hx : (x : ℕ) < 5 + 1 := by have := x.isLt; have hs := b20RCell_span; omega
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have e : ∀ y, y ∈ profCols b20MateR ↔ y = 2 ∨ y = 3 ∨ y = 5 ∨ y = 6 ∨ y = 8 ∨ y = 9 ∨ y = 12 ∨
      y = 14 ∨ y = 15 ∨ y = 17 ∨ y = 18 := by
    intro y; rw [b20MateR_cols]; simp
  rw [h, mem_compSet_iff, e]
  omega

private theorem b20RCell_row (x : Fin (Prof.span b20RCell + 1)) :
    x ∈ Finset.univ.image (Prof.properRow b20RCell) ↔ (x : ℕ) = 2 ∨ (x : ℕ) = 4 := by
  have h := properRow_iff b20MateR_comp x
  have hx : (x : ℕ) < 5 + 1 := by have := x.isLt; have hs := b20RCell_span; omega
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  have e : ∀ y, y ∈ profRows b20MateR ↔ y = 2 ∨ y = 4 ∨ y = 5 ∨ y = 8 ∨ y = 10 ∨ y = 11 ∨ y = 13 ∨
      y = 14 ∨ y = 16 ∨ y = 17 ∨ y = 19 := by
    intro y; rw [b20MateR_rows]; simp
  rw [h, mem_compSet_iff, e]
  omega

/-- **A board with the selection `{2, 3}`, `{2, 4}` is the proper padded inverse of the cell
profile.**  This applies to the child boards of the occurrences of the mate and of the source. -/
theorem b20RG_eq_cell_of_sel {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    {CY IY : Finset (Fin (5 + 1))} (hY : IsPaddedInverse (mulMat 5 jtSeries) LY CY IY)
    (hC : CY = {2, 3}) (hI : IY = {2, 4}) :
    LY = (b20RCell_span ▸ Prof.properPaddedInverse b20RCell :
      Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) := by
  have key : ∀ (m : ℕ) (hm : Prof.span b20RCell = m)
      (LY : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (CY IY : Finset (Fin (m + 1))),
      IsPaddedInverse (mulMat m jtSeries) LY CY IY →
      (∀ x : Fin (m + 1), x ∈ CY ↔ (x : ℕ) = 2 ∨ (x : ℕ) = 3) →
      (∀ x : Fin (m + 1), x ∈ IY ↔ (x : ℕ) = 2 ∨ (x : ℕ) = 4) →
      LY = (hm ▸ Prof.properPaddedInverse b20RCell :
        Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) := by
    intro m hm
    subst hm
    intro LY CY IY hLY hC hI
    have hP := Prof.isPaddedInverse_properPaddedInverse b20RCell
    have e1' : CY = Finset.univ.image (Prof.properCol b20RCell) := by
      ext x; rw [hC, b20RCell_col]
    have e2' : IY = Finset.univ.image (Prof.properRow b20RCell) := by
      ext x; rw [hI, b20RCell_row]
    rw [e1', e2'] at hLY
    exact hLY.unique hP
  refine key 5 b20RCell_span LY CY IY hY ?_ ?_
  · intro x; rw [hC]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; rfl
  · intro x; rw [hI]; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; rfl

/-- **Every child board of an occurrence of the mate is the proper padded inverse of the cell
profile.** -/
theorem b20RG_child_eq_cell {f : Lambda} (O : ProfileOcc b20MateR f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    LY = (b20RCell_span ▸ Prof.properPaddedInverse b20RCell :
      Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) := by
  obtain ⟨e1, e2⟩ := b20RG_childSel O hk h
  exact b20RG_eq_cell_of_sel h.1 (by rw [e1]; rfl) (by rw [e2]; rfl)

/-- A child board of the first occurrence of `pairF` in the mate. -/
theorem b20RG_childBoard_exists {f : Lambda} (hf : f = pairF) (O : ProfileOcc b20MateR f 5)
    {k : ℕ} (hk : k < O.r) :
    ∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O.mate k LY CY IY := by
  subst hf
  have hd : MvPolynomial.pderiv (5 : ℕ).toPNat' pairF ∉ Ideal.span {pairF} := by
    rw [← b20_f_mate]
    exact (Grid.compSchur_topLetter b20Mate_comp (by norm_num)).2
  obtain ⟨LY, CY, IY, hY, hC, hI⟩ := child_board_sel O.mate (by norm_num) hk hd
    (O.mate_occ_eq hk |>.imp fun ε h => h)
  exact ⟨LY, CY, IY, hY, hC, hI⟩

/-- **`hWag` at the pair.**  The multiplier of the proper board of the cell profile agrees through
degree `w = 2` with that of the proper board of the mate. -/
theorem b20RG_hWag : ∀ i, i ≤ 2 →
    coeff i (boardW (Prof.span b20RCell) (Prof.properPaddedInverse b20RCell) jtSeries) =
      coeff i (boardW (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) := by
  have hf : (compProfile b20Mate_comp).schur = pairF := b20_f_mate
  let O := b20R_setting.O₂
  obtain ⟨LY, CY, IY, h⟩ := b20RG_childBoard_exists hf O O.r_pos
  have key : ∀ (m : ℕ) (hm : Prof.span b20RCell = m),
      boardW m (hm ▸ Prof.properPaddedInverse b20RCell) jtSeries =
        boardW (Prof.span b20RCell) (Prof.properPaddedInverse b20RCell) jtSeries := by
    intro m hm; subst hm; rfl
  intro i hi
  rw [← key 5 b20RCell_span, ← b20RG_child_eq_cell O O.r_pos h]
  exact (b20RG_window_heads O O.r_pos h).2 i hi

/-- The proper board of the mate has the cut at `6 = p + w + 1`. -/
theorem b20RG_cut6 : IsCut (Prof.properPaddedInverse b20MateR) 6 := by
  refine isCut_properPadded_generic b20MateR (by norm_num) (by rw [b20MateR_span]; norm_num) ?_
  have := b20RG_height 5 (by norm_num)
  have h6 : hAt (profRows b20MateR, profCols b20MateR) (5 + 1) = 0 := by
    rw [b20MateR_rows, b20MateR_cols]; decide +kernel
  show heightB b20MateR.cells 5 = 1
  omega

theorem b20RG_bal : Bal (valSet (Finset.univ.image (Prof.properRow b20MateR)))
    (valSet (Finset.univ.image (Prof.properCol b20MateR))) 3 := by
  rw [valSet_image_row, valSet_image_col, b20MateR_rows, b20MateR_cols]
  unfold Bal below; decide +kernel

theorem b20RG_balT :
    Bal (valSet ((Finset.univ.image (Prof.properCol b20MateR)).map Fin.revPerm.toEmbedding))
      (valSet ((Finset.univ.image (Prof.properRow b20MateR)).map Fin.revPerm.toEmbedding)) 3 := by
  rw [valSet_map_rev_col, valSet_map_rev_row, profRows_rotate (P := b20MateR), profCols_rotate (P := b20MateR), b20MateR_span,
    b20MateR_rows, b20MateR_cols]
  unfold Bal below; decide +kernel

/-- **`hB`**: the block `B₁⁺` of the proper board of the mate at `p = 3` is free of every letter
`h_S`, `S ≥ 3`. -/
theorem b20RG_hB (S : ℕ+) (hS : 3 ≤ (S : ℕ)) (i j : Fin (2 + 1)) :
    LetterFree S (Operators.blk
      (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) 3 3 (2 + 1) i j) :=
  blk_projOp_letterFree (a := 3) (by norm_num) hS
    (Prof.isPaddedInverse_properPaddedInverse b20MateR) (Prof.properPadded_zero_notMem b20MateR)
    (by norm_num) (by rw [b20MateR_span]; norm_num) b20RG_bal (by rw [b20MateR_span]; norm_num)
    b20RG_boardCuts.1 b20RG_cut6 i j

/-- **`hρ`**: the ratios `ρ_j / ρ_w` of the multiplier of the mate board are free of `h_S`,
`S ≥ 3`. -/
theorem b20RG_hρ (S : ℕ+) (hS : 3 ≤ (S : ℕ)) (j : Fin (2 + 1)) :
    LetterFree S (rhoRow 2 (boardW (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR)
        jtSeries) j /
      rhoRow 2 (boardW (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries)
        (Fin.last 2)) :=
  rho_ratio_letterFree_of_bal (p := 3) (by norm_num) hS
    (Prof.isPaddedInverse_properPaddedInverse b20MateR) (Prof.properPadded_zero_notMem b20MateR)
    (Prof.properPadded_last_notMem b20MateR) (by norm_num) (by rw [b20MateR_span]; norm_num)
    b20RG_bal b20RG_balT j

private theorem isCut_top' {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    IsCut L (m + 1) := by
  intro k l hk hl
  unfold Operators.ext
  rw [dite_eq_right_iff]
  intro h
  omega

/-- **`hT`**: the terminal heads of end heads whose blocks are those of a cell board with the
selection `{2, 3}`, `{2, 4}` and the cut at `3` are free of every letter `h_S`, `S ≥ 3`.  This holds
for the child boards of the occurrences of the source and of the mate. -/
theorem b20RG_hT (S : ℕ+) (hS : 3 ≤ (S : ℕ))
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hY : IsPaddedInverse (mulMat 5 jtSeries) LY CY IY)
    (hC : CY = {2, 3}) (hI : IY = {2, 4})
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
board `(CY, IY) = ({2, 3}, {2, 4})`. -/
private theorem sel_facts {CY IY : Finset (Fin (5 + 1))} (hC : CY = {2, 3}) (hI : IY = {2, 4})
    (h1 : 2 + 1 ≤ Prof.span b20MateR + 1) (h2 : 2 + 1 ≤ 5 + 1) :
    (∀ x : Fin (2 + 1), Fin.castLE h1 x ∈ Finset.univ.image (Prof.properCol b20MateR) ↔
      Fin.castLE h2 x ∈ CY) ∧
    (∀ x : Fin (2 + 1), Fin.castLE h1 x ∈ Finset.univ.image (Prof.properRow b20MateR) ↔
      Fin.castLE h2 x ∈ IY) ∧
    (∀ x : Fin (2 + 1), Fin.castLE h1 x ∈
        (Finset.univ.image (Prof.properRow b20MateR)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE h2 x ∈ IY.map Fin.revPerm.toEmbedding) ∧
    (∀ x : Fin (2 + 1), Fin.castLE h1 x ∈
        (Finset.univ.image (Prof.properCol b20MateR)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE h2 x ∈ CY.map Fin.revPerm.toEmbedding) := by
  have hsp : Prof.span b20MateR = 20 := b20MateR_span
  subst hC hI
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [mem_imgCol']; fin_cases x <;> simp [b20MateR_cols]
  · rw [mem_imgRow']; fin_cases x <;> simp [b20MateR_rows]
  · rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow']
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, b20MateR_rows]
    fin_cases x <;> simp [hsp]
  · rw [Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol']
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, b20MateR_cols]
    fin_cases x <;> simp [hsp]

/-- The initial heads of the turned proper board of the mate and of a turned child board agree. -/
theorem b20RG_window_heads_turn {f : Lambda} (O : ProfileOcc b20MateR f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span b20MateR) (antiT (Prof.properPaddedInverse b20MateR))
        jtSeries) 0 0 (2 + 1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 0 0 (2 + 1) := by
  obtain ⟨e1, e2⟩ := b20RG_childSel O hk h
  obtain ⟨c3, cT3⟩ := b20RG_boardCuts
  have hsp : Prof.span b20MateR = 20 := b20MateR_span
  have h1 : 2 + 1 ≤ Prof.span b20MateR + 1 := by rw [hsp]; norm_num
  have h2 : 2 + 1 ≤ 5 + 1 := by norm_num
  obtain ⟨S1, S2, S3, S4⟩ := sel_facts (CY := CY) (IY := IY) (by rw [e1]; rfl) (by rw [e2]; rfl) h1 h2
  have hcY := b20RG_childCuts O hk h
  have hcYT : IsCut (antiT LY) 3 := isCut_antiT_of LY (by simpa using hcY)
  have hY := h.2.1
  refine (window_heads_of_sel (p := 3) (w := 2) (by norm_num) (by rw [hsp]; norm_num)
    (isPaddedInverse_antiT (Prof.isPaddedInverse_properPaddedInverse b20MateR))
    ?_ (isPaddedInverse_antiT h.1) ?_ hcYT hcYT cT3 ?_ S3 S4 ?_ ?_).1
  · intro hm
    rw [mem_map_rev] at hm
    exact Prof.properPadded_last_notMem b20MateR (by simpa using hm)
  · intro hm
    rw [mem_map_rev] at hm
    exact (ischild_zero_last O.mate hk h).2 (by simpa using hm)
  · rw [Operators.antiT_antiT]; exact c3
  · intro x
    rw [map_rev_rev, map_rev_rev]; exact (S1 x)
  · intro x
    rw [map_rev_rev, map_rev_rev]; exact (S2 x)

private theorem b20RG_units :
    constantCoeff (unitU (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) ≠ 0 ∧
    constantCoeff (unitU (Prof.span b20MateR) (antiT (Prof.properPaddedInverse b20MateR))
      jtSeries) ≠ 0 := by
  have hY := Prof.isPaddedInverse_properPaddedInverse b20MateR
  have hY' := isPaddedInverse_antiT hY
  refine ⟨?_, ?_⟩
  · rw [Domino.constantCoeff_unitU hY (Prof.properPadded_zero_notMem b20MateR)]
    exact one_ne_zero
  · rw [Domino.constantCoeff_unitU hY' (by
      intro hm
      rw [mem_map_rev, Fin.rev_zero] at hm
      exact Prof.properPadded_last_notMem b20MateR hm)]
    exact one_ne_zero

/-- **The terminal block of the turned proper board of the mate** at `M p = 18` is the terminal
block of the turned child board at `p`, as matrices. -/
theorem b20RG_T_minus {f : Lambda} (O : ProfileOcc b20MateR f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span b20MateR) (antiT (Prof.properPaddedInverse b20MateR))
        jtSeries) 18 18 (2 + 1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 3 3 (2 + 1) := by
  obtain ⟨c3, cT3⟩ := b20RG_boardCuts
  have hsp : Prof.span b20MateR = 20 := b20MateR_span
  obtain ⟨hU, hU'⟩ := b20RG_units
  have hcY := b20RG_childCuts O hk h
  obtain ⟨h0, hl⟩ := ischild_zero_last O.mate hk h
  have key := blk_projOp_antiT_adj (w := 2) (a := 0) (a' := 18) (by rw [hsp])
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using c3)
    (isCut_antiT_of _ (by
      have e : Prof.span b20MateR + 1 - 18 = 3 := by rw [hsp]
      rw [e]; exact c3))
    (by
      have e : 18 + (2 + 1) = Prof.span b20MateR + 1 := by rw [hsp]
      rw [e]; exact isCut_top' _) hU hU'
  have hb : jtSeries * unitU (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries *
      unitU (Prof.span b20MateR) (antiT (Prof.properPaddedInverse b20MateR)) jtSeries =
      boardW (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries := by
    unfold boardW wOf; ring
  rw [key, hb, child_turn_head (by norm_num) h.1 h0 hl hcY hcY,
    gram_congr (fun n hn => ((b20RG_window_heads O hk h).2 n hn).symm),
    (b20RG_window_heads O hk h).1]

/-- **The terminal block of the proper board of the mate** at `M p = 18` is the terminal block
of the child board at `p`, as matrices. -/
theorem b20RG_T_plus {f : Lambda} (O : ProfileOcc b20MateR f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries)
        18 18 (2 + 1) = Operators.blk (projOp 5 LY jtSeries) 3 3 (2 + 1) := by
  obtain ⟨c3, cT3⟩ := b20RG_boardCuts
  have hsp : Prof.span b20MateR = 20 := b20MateR_span
  obtain ⟨hU, hU'⟩ := b20RG_units
  have hcY := b20RG_childCuts O hk h
  have hcYT : IsCut (antiT LY) 3 := isCut_antiT_of LY (by simpa using hcY)
  obtain ⟨h0, hl⟩ := ischild_zero_last O.mate hk h
  have key := blk_projOp_antiT_adj (w := 2) (a := 0) (a' := 18)
    (L := antiT (Prof.properPaddedInverse b20MateR)) (by rw [hsp])
    (fun k l hk _ => absurd hk (Nat.not_lt_zero _)) (by simpa using cT3)
    (isCut_antiT_of _ (by
      have e : Prof.span b20MateR + 1 - 18 = 3 := by rw [hsp]
      rw [e]; exact cT3))
    (by
      have e : 18 + (2 + 1) = Prof.span b20MateR + 1 := by rw [hsp]
      rw [e]; exact isCut_top' _) hU' (by rw [Operators.antiT_antiT]; exact hU)
  rw [Operators.antiT_antiT] at key
  have hb : jtSeries * unitU (Prof.span b20MateR) (antiT (Prof.properPaddedInverse b20MateR))
      jtSeries * unitU (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries =
      boardW (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries := by
    unfold boardW wOf; ring
  have hbY : boardW 5 (antiT LY) jtSeries = boardW 5 LY jtSeries := by
    unfold boardW wOf; rw [Operators.antiT_antiT]; ring
  have hY' := isPaddedInverse_antiT h.1
  have hct := child_turn_head (LY := antiT LY) (by norm_num) hY'
    (by intro hm; rw [mem_map_rev, Fin.rev_zero] at hm; exact hl hm)
    (by intro hm; rw [mem_map_rev, Fin.rev_last] at hm; exact h0 hm) hcYT hcYT
  rw [Operators.antiT_antiT, hbY] at hct
  rw [key, hb, hct, gram_congr (fun n hn => ((b20RG_window_heads O hk h).2 n hn).symm),
    b20RG_window_heads_turn O hk h]

/-- The series `W` of the proper board of the mate. -/
noncomputable abbrev b20RW : LambdaField⟦X⟧ :=
  boardW (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries

theorem b20RW_const : constantCoeff b20RW ≠ 0 := by
  have hL := Prof.isPaddedInverse_properPaddedInverse b20MateR
  have hL' := isPaddedInverse_antiT hL
  have hU : constantCoeff (unitU (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries) = 1 :=
    SkewRestorationClock.Domino.constantCoeff_unitU hL (Prof.properPadded_zero_notMem b20MateR)
  have hU' : constantCoeff (unitU (Prof.span b20MateR)
      (antiT (Prof.properPaddedInverse b20MateR)) jtSeries) = 1 :=
    SkewRestorationClock.Domino.constantCoeff_unitU hL' (by
      intro hm
      rw [mem_map_rev, Fin.rev_zero] at hm
      exact Prof.properPadded_last_notMem b20MateR hm)
  unfold b20RW boardW wOf
  rw [map_mul, map_mul, constantCoeff_jtSeries, hU, hU']
  simp

/-- **The hypotheses of the terminal-block theorems are met at the half-turned mate.**  The
occurrence of the prime in the half-turned mate has a child board, and for it both terminal
blocks agree with those of the proper board of the mate. -/
theorem b20RG_terminal_witness :
    ∃ (O : ProfileOcc b20MateR (compProfile b20Mate_comp).schur 5) (k : ℕ) (hk : k < O.r)
      (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1)))
      (h : IsChildBoard O.mate k LY CY IY),
      Operators.blk (projOp (Prof.span b20MateR) (Prof.properPaddedInverse b20MateR) jtSeries)
          18 18 (2 + 1) = Operators.blk (projOp 5 LY jtSeries) 3 3 (2 + 1) ∧
        Operators.blk (projOp (Prof.span b20MateR) (antiT (Prof.properPaddedInverse b20MateR))
          jtSeries) 18 18 (2 + 1) = Operators.blk (projOp 5 (antiT LY) jtSeries) 3 3 (2 + 1) := by
  have hf : (compProfile b20Mate_comp).schur = pairF := b20_f_mate
  let O := b20R_setting.O₂
  obtain ⟨LY, CY, IY, h⟩ := b20RG_childBoard_exists hf O O.r_pos
  exact ⟨O, 0, O.r_pos, LY, CY, IY, h, b20RG_T_plus O O.r_pos h, b20RG_T_minus O O.r_pos h⟩

end SkewRestorationClock.Cell
