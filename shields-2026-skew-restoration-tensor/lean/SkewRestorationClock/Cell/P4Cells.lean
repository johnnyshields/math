/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/P4Cells.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairP4W1
import SkewRestorationClock.Cell.Pair20Cells

/-!
# The source side of the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

The source is `p4Mate` (span `17`, the component `[4, 9]`), the prime `p4F` of span `5`; the
mate of the instance is `p4Src` (opening `8 > 5`).  For every `ProfileOcc` `O` of `p4F` on
`p4Mate`:
`p4M_start` (the opening is `4`), `p4M_childSel` (the selection of a child board is `{1,2,4}`,
`{1,2,4}`), `p4M_childBoard_eq` (all child boards are equal), `p4M_childCuts` (the cuts at `2`,
`4`),
`p4M_parentCuts` (the cuts of the proper board at `12`, `14` and of its turn at `4`, `6`) and
`p4M_hcap` (the initial head of a child board against the head of the proper board at `12`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- The columns of the cell board of the `p = 4` pair. -/
def p4C124 : Finset (Fin (5 + 1)) := {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨4, by omega⟩}

theorem p4M_start {f : Lambda} (O : ProfileOcc p4Mate f 5) {k : ℕ} (hk : k < O.r) :
    O.a (k + 1) = 4 := by
  have hc := O.flags.comp k hk
  rw [O.e_eq k hk] at hc
  exact p4Mate_span5 _ hc

theorem p4M_childSel {f : Lambda} (O : ProfileOcc p4Mate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) : CY = p4C124 ∧ IY = p4C124 := by
  have hs := O.e_eq k hk
  have hst := p4M_start O hk
  constructor
  · ext ⟨x, hx⟩
    have := h.2.1 x hx
    change (⟨x, hx⟩ ∈ CY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qc (profCols p4Mate) O.r O.a) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qc_iff hk] at this
    simp only [p4C124, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, p4Mate_cols, hst]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  · ext ⟨x, hx⟩
    have := h.2.2 x hx
    change (⟨x, hx⟩ ∈ IY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qr (profRows p4Mate) O.r O.e) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qr_iff hk] at this
    simp only [p4C124, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, p4Mate_rows]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

theorem p4M_childBoard_eq {f : Lambda} (O : ProfileOcc p4Mate f 5) {k k' : ℕ}
    (hk : k < O.r) (hk' : k' < O.r)
    {LY LY' : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY CY' IY' : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) (h' : IsChildBoard O.mate k' LY' CY' IY') :
    LY = LY' := by
  obtain ⟨e1, e2⟩ := p4M_childSel O hk h
  obtain ⟨e1', e2'⟩ := p4M_childSel O hk' h'
  have h2 : IsPaddedInverse (mulMat 5 jtSeries) LY' CY IY := by
    have := h'.1
    rw [e1', e2'] at this
    rw [e1, e2]; exact this
  exact h.1.unique h2

theorem p4M_hAt : hAt (profRows p4Mate, profCols p4Mate) (5 + 1) = 1 ∧
    hAt (profRows p4Mate, profCols p4Mate) (7 + 1) = 1 ∧
    hAt (profRows p4Mate, profCols p4Mate) (11 + 1) = 0 ∧
    hAt (profRows p4Mate, profCols p4Mate) (13 + 1) = 0 := by
  rw [p4Mate_rows, p4Mate_cols]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem p4M_height (k : ℕ) (hk : k < 17) :
    hAt (profRows p4Mate, profCols p4Mate) (k + 1) = heightB p4Mate.cells k - 1 :=
  hAt_eq_heightB p4Mate (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (by rw [p4Mate_span]; exact hk)

/-- Each child board of the source has the cuts at `2 = w + 1` and `4 = p`. -/
theorem p4M_childCuts {f : Lambda} (O : ProfileOcc p4Mate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) : IsCut LY 2 ∧ IsCut LY 4 := by
  have hs := O.e_eq k hk
  have hst := p4M_start O hk
  have hc := O.flags.comp k hk
  have hb : O.e k < Prof.span p4Mate := by rw [p4Mate_span]; omega
  obtain ⟨h6, h8, -, -⟩ := p4M_hAt
  refine ⟨childBoard_isCut_of_height O hk h (by norm_num) (by norm_num) ?_,
    childBoard_isCut_of_height O hk h (by norm_num) (by norm_num) ?_⟩
  · rw [heightB_compProfile p4Mate hc hb (j := 2 - 1) (by omega)]
    have := p4M_height 5 (by norm_num)
    rw [hst]; norm_num; omega
  · rw [heightB_compProfile p4Mate hc hb (j := 4 - 1) (by omega)]
    have := p4M_height 7 (by norm_num)
    rw [hst]; norm_num; omega

/-- The proper board of the source has the cuts at `12`, `14`, and its turn at `4`, `6`. -/
theorem p4M_parentCuts :
    IsCut (Prof.properPaddedInverse p4Mate) 12 ∧ IsCut (Prof.properPaddedInverse p4Mate) 14 ∧
    IsCut (antiT (Prof.properPaddedInverse p4Mate)) 4 ∧
    IsCut (antiT (Prof.properPaddedInverse p4Mate)) 6 := by
  obtain ⟨-, -, h12, h14⟩ := p4M_hAt
  have c12 : IsCut (Prof.properPaddedInverse p4Mate) 12 := by
    refine isCut_properPadded_generic p4Mate (by norm_num) (by rw [p4Mate_span]; norm_num) ?_
    have := p4M_height 11 (by norm_num)
    show heightB p4Mate.cells 11 = 1
    omega
  have c14 : IsCut (Prof.properPaddedInverse p4Mate) 14 := by
    refine isCut_properPadded_generic p4Mate (by norm_num) (by rw [p4Mate_span]; norm_num) ?_
    have := p4M_height 13 (by norm_num)
    show heightB p4Mate.cells 13 = 1
    omega
  refine ⟨c12, c14, isCut_antiT_of _ ?_, isCut_antiT_of _ ?_⟩
  · have e : Prof.span p4Mate + 1 - 4 = 14 := by rw [p4Mate_span]
    rw [e]; exact c14
  · have e : Prof.span p4Mate + 1 - 6 = 12 := by rw [p4Mate_span]
    rw [e]; exact c12

/-- **`hcap` at the source**: the initial head of a child board agrees off the first row with the
head of the proper board at the end window `12`. -/
theorem p4M_hcap {f : Lambda} (O : ProfileOcc p4Mate f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    InitialCap (Operators.blk (projOp 5 LY jtSeries) 0 0 (1 + 1))
      (Operators.blk (projOp (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries)
        12 12 (1 + 1)) := by
  obtain ⟨e1, e2⟩ := p4M_childSel O hk h
  obtain ⟨c12, c14, -, -⟩ := p4M_parentCuts
  have hsp : Prof.span p4Mate = 17 := p4Mate_span
  have hw₁ : 12 + (1 + 1) ≤ Prof.span p4Mate + 1 := by rw [hsp]; norm_num
  have hw₂ : 0 + (1 + 1) ≤ 5 + 1 := by norm_num
  refine hcap_of_sel p4Mate h.1 (ischild_zero_last O.mate hk h).1 hw₁ hw₂ c12 c14
    (p4M_childCuts O hk h).1 ?_ ?_ ?_ ?_
  · intro c hc
    rw [posSet_imgCol p4Mate (by rw [hsp]; omega), p4Mate_cols, e1]
    simp only [posSet, p4C124, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      Fin.mk.injEq]
    interval_cases c <;> simp
  · intro c hc
    rw [posSet_imgRow p4Mate (by rw [hsp]; omega), p4Mate_rows, e2]
    simp only [posSet, p4C124, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton,
      Fin.mk.injEq]
    interval_cases c <;> simp
  · intro j hj
    rw [Ribbon.mem_winSel_iff] at hj ⊢
    rw [e2] at hj
    rw [mem_imgRow, p4Mate_rows]
    fin_cases j <;> simp_all [winEmb, p4C124]
  · intro j hj
    rw [Ribbon.mem_winSel_iff, mem_imgCol, p4Mate_cols] at hj
    rw [Finset.mem_insert, Ribbon.mem_winSel_iff, e1]
    fin_cases j <;> simp_all [winEmb, p4C124]

end SkewRestorationClock.Cell
