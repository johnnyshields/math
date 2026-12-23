/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20Src.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairN20bOcc
import SkewRestorationClock.Cell.Pair20Cells
import SkewRestorationClock.Cell.Pair20SrcW

/-!
# The source side of the `N = 20` pair with a nonspanning first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

For every `ProfileOcc` `O` of a prime of span `5` on `b20Partner` (`p = 3`, `w = 2`, span `20`, the
only component of span `5` is `[6, 11]`): the opening `6`, the child selections `{1, 3}`, `{2, 3}`,
the cut of every child board at `3`, the cuts of the proper board at the end window `15`, `18`
and of its turn at `3`, `6`, `hcap` against the end window, and the agreement of the initial head
and of the multiplier `W` through degree `2` with every child board.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- The opening of an occurrence of span `5` in the source is `6`. -/
theorem b20Src_start {f : Lambda} (O : ProfileOcc b20Partner f 5) {k : ℕ} (hk : k < O.r) :
    O.a (k + 1) = 6 := by
  have hc := O.flags.comp k hk
  rw [O.e_eq k hk] at hc
  exact b20Partner_span5 _ hc

/-- The selection of a child board of the source. -/
theorem b20Src_childSel {f : Lambda} (O : ProfileOcc b20Partner f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    CY = {⟨1, by omega⟩, ⟨3, by omega⟩} ∧ IY = {⟨2, by omega⟩, ⟨3, by omega⟩} := by
  have hs := O.e_eq k hk
  have hst := b20Src_start O hk
  have hcols := b20Partner_cols
  have hrows := b20Partner_rows
  constructor
  · ext ⟨x, hx⟩
    have := h.2.1 x hx
    change (⟨x, hx⟩ ∈ CY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qc (profCols b20Partner) O.r O.a) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qc_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hcols]
    rw [hst]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · ext ⟨x, hx⟩
    have := h.2.2 x hx
    change (⟨x, hx⟩ ∈ IY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qr (profRows b20Partner) O.r O.e) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qr_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hrows]
    rw [hst] at hs ⊢; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- All child boards of an occurrence of the source are equal. -/
theorem b20Src_childBoard_eq {f : Lambda} (O : ProfileOcc b20Partner f 5) {k k' : ℕ}
    (hk : k < O.r) (hk' : k' < O.r)
    {LY LY' : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY CY' IY' : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) (h' : IsChildBoard O.mate k' LY' CY' IY') :
    LY = LY' := by
  obtain ⟨e1, e2⟩ := b20Src_childSel O hk h
  obtain ⟨e1', e2'⟩ := b20Src_childSel O hk' h'
  have h2 : IsPaddedInverse (mulMat 5 jtSeries) LY' CY IY := by
    rw [e1, e2, ← e1', ← e2']; exact h'.1
  exact h.1.unique h2


/-- The weak heights of the proper flags of the source at the ends of the cells and of the end
window. -/
theorem b20Src_hAt : hAt (profRows b20Partner, profCols b20Partner) (8 + 1) = 1 ∧
    hAt (profRows b20Partner, profCols b20Partner) (14 + 1) = 0 ∧
    hAt (profRows b20Partner, profCols b20Partner) (17 + 1) = 0 := by
  rw [b20Partner_rows, b20Partner_cols]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

theorem b20Src_height (k : ℕ) (hk : k < 20) :
    hAt (profRows b20Partner, profCols b20Partner) (k + 1) = heightB b20Partner.cells k - 1 :=
  hAt_eq_heightB b20Partner (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (by rw [b20Partner_span]; exact hk)

/-- Each child board of the source has the cut at `3 = w + 1 = p`. -/
theorem b20Src_childCuts {f : Lambda} (O : ProfileOcc b20Partner f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) : IsCut LY 3 := by
  have hs := O.e_eq k hk
  have hst := b20Src_start O hk
  have hc := O.flags.comp k hk
  refine childBoard_isCut_of_height O hk h (by norm_num) (by norm_num) ?_
  have hb : O.e k < Prof.span b20Partner := by rw [b20Partner_span]; omega
  rw [heightB_compProfile b20Partner hc hb (j := 3 - 1) (by omega)]
  obtain ⟨h9, -, -⟩ := b20Src_hAt
  have := b20Src_height 8 (by norm_num)
  rw [hst]; norm_num; omega

/-- The proper board of the source has the cuts at the end window `15`, `18`, and its turn at `3`
and `6`. -/
theorem b20Src_parentCuts :
    IsCut (Prof.properPaddedInverse b20Partner) 15 ∧
    IsCut (Prof.properPaddedInverse b20Partner) 18 ∧
    IsCut (antiT (Prof.properPaddedInverse b20Partner)) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse b20Partner)) 6 := by
  obtain ⟨-, h15, h18⟩ := b20Src_hAt
  have c15 : IsCut (Prof.properPaddedInverse b20Partner) 15 := by
    refine isCut_properPadded_generic b20Partner (by norm_num)
      (by rw [b20Partner_span]; norm_num) ?_
    have := b20Src_height 14 (by norm_num)
    show heightB b20Partner.cells 14 = 1
    omega
  have c18 : IsCut (Prof.properPaddedInverse b20Partner) 18 := by
    refine isCut_properPadded_generic b20Partner (by norm_num)
      (by rw [b20Partner_span]; norm_num) ?_
    have := b20Src_height 17 (by norm_num)
    show heightB b20Partner.cells 17 = 1
    omega
  refine ⟨c15, c18, isCut_antiT_of _ ?_, isCut_antiT_of _ ?_⟩
  · have e : Prof.span b20Partner + 1 - 3 = 18 := by rw [b20Partner_span]
    rw [e]; exact c18
  · have e : Prof.span b20Partner + 1 - 6 = 15 := by rw [b20Partner_span]
    rw [e]; exact c15


/-- **`hcap` at the source**: the initial head of a child board agrees off the first row with the
head of the proper board at the end window `15`. -/
theorem b20Src_hcap {f : Lambda} (O : ProfileOcc b20Partner f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    InitialCap (Operators.blk (projOp 5 LY jtSeries) 0 0 (2 + 1))
      (Operators.blk (projOp (Prof.span b20Partner) (Prof.properPaddedInverse b20Partner) jtSeries)
        15 15 (2 + 1)) := by
  obtain ⟨e1, e2⟩ := b20Src_childSel O hk h
  obtain ⟨c15, c18, -, -⟩ := b20Src_parentCuts
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  have hw₁ : 15 + (2 + 1) ≤ Prof.span b20Partner + 1 := by rw [hsp]; norm_num
  have hw₂ : 0 + (2 + 1) ≤ 5 + 1 := by norm_num
  refine hcap_of_sel b20Partner h.1 (ischild_zero_last O.mate hk h).1 hw₁ hw₂ c15 c18
    (b20Src_childCuts O hk h) ?_ ?_ ?_ ?_
  · intro c hc
    rw [posSet_imgCol b20Partner (by rw [hsp]; omega), b20Partner_cols, e1]
    simp only [posSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    interval_cases c <;> simp
  · intro c hc
    rw [posSet_imgRow b20Partner (by rw [hsp]; omega), b20Partner_rows, e2]
    simp only [posSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    interval_cases c <;> simp
  · intro j hj
    rw [Ribbon.mem_winSel_iff] at hj ⊢
    rw [e2] at hj
    rw [mem_imgRow, b20Partner_rows]
    fin_cases j <;> simp_all [winEmb]
  · intro j hj
    rw [Ribbon.mem_winSel_iff, mem_imgCol, b20Partner_cols] at hj
    rw [Finset.mem_insert, Ribbon.mem_winSel_iff, e1]
    fin_cases j <;> simp_all [winEmb]



open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- The proper board of the source has the cut at `3`. -/
theorem b20Src_cut3 : IsCut (Prof.properPaddedInverse b20Partner) 3 := by
  have h3 : hAt (profRows b20Partner, profCols b20Partner) (2 + 1) = 0 := by
    rw [b20Partner_rows, b20Partner_cols]; decide +kernel
  refine isCut_properPadded_generic b20Partner (by norm_num) (by rw [b20Partner_span]; norm_num) ?_
  have := b20Src_height 2 (by norm_num)
  show heightB b20Partner.cells 2 = 1
  omega

/-- **The first windows of the source board and of a child board agree.** -/
theorem b20Src_window_heads {f : Lambda} (O : ProfileOcc b20Partner f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    Operators.blk (projOp (Prof.span b20Partner) (Prof.properPaddedInverse b20Partner) jtSeries)
        0 0 (2 + 1) = Operators.blk (projOp 5 LY jtSeries) 0 0 (2 + 1) ∧
      ∀ i, i ≤ 2 → coeff i (boardW 5 LY jtSeries) =
        coeff i (boardW (Prof.span b20Partner) (Prof.properPaddedInverse b20Partner) jtSeries) := by
  obtain ⟨e1, e2⟩ := b20Src_childSel O hk h
  obtain ⟨-, -, k3, -⟩ := b20Src_parentCuts
  have hsp : Prof.span b20Partner = 20 := b20Partner_span
  refine window_heads_of_sel (p := 3) (w := 2) (by norm_num) (by rw [hsp]; norm_num)
    (Prof.isPaddedInverse_properPaddedInverse b20Partner) (Prof.properPadded_zero_notMem b20Partner)
    h.1 (ischild_zero_last O.mate hk h).1 (b20Src_childCuts O hk h) (b20Src_childCuts O hk h)
    b20Src_cut3 k3 ?_ ?_ ?_ ?_
  · intro x
    rw [mem_imgCol, e1]
    fin_cases x <;> simp [b20Partner_cols]
  · intro x
    rw [mem_imgRow, e2]
    fin_cases x <;> simp [b20Partner_rows]
  · intro x
    rw [e2, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgRow]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, b20Partner_rows]
    fin_cases x <;> simp [hsp]
  · intro x
    rw [e1, Finset.mem_map_equiv, Finset.mem_map_equiv, Fin.revPerm_symm, mem_imgCol]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, b20Partner_cols]
    fin_cases x <;> simp [hsp]


end SkewRestorationClock.Cell
