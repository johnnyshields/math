/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20Cells.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.Pair20
import SkewRestorationClock.Cell.SourceLastSel
import SkewRestorationClock.Cell.CompHeights
import SkewRestorationClock.Windows.BordersWinChildCuts

/-!
# The source side of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

For every `ProfileOcc` `O` of a prime of span `5` on `pairSrc` (`p = 3`, `w = 2`, span `20`):

* `pairSrc_start`: the openings of the occurrences are `3` or `9`;
* `pairSrc_childSel`: the selection of every child board is `{1, 3}`, `{2, 3}`;
* `pairSrc_childBoard_eq`: all child boards are equal;
* `pairSrc_childCuts`: each child board has the cut at `3 = w + 1 = p`;
* `pairSrc_parentCuts`: the proper board has the cuts at the end window `15` and `18`, and its
  turn at `3` and `6`;
* `pairSrc_hcap`: the initial head of a child board agrees with the head of the proper board at
  `15` off the first row.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- The openings of the occurrences of span `5` in the source are `3` or `9`. -/
theorem pairSrc_start {f : Lambda} (O : ProfileOcc pairSrc f 5) {k : ℕ} (hk : k < O.r) :
    O.a (k + 1) = 3 ∨ O.a (k + 1) = 9 := by
  have hc := O.flags.comp k hk
  rw [O.e_eq k hk] at hc
  exact pairSrc_span5 _ hc

/-- The selection of a child board of the source. -/
theorem pairSrc_childSel {f : Lambda} (O : ProfileOcc pairSrc f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    CY = {⟨1, by omega⟩, ⟨3, by omega⟩} ∧ IY = {⟨2, by omega⟩, ⟨3, by omega⟩} := by
  have hs := O.e_eq k hk
  have hst := pairSrc_start O hk
  have hcols := pairSrc_cols
  have hrows := pairSrc_rows
  constructor
  · ext ⟨x, hx⟩
    have := h.2.1 x hx
    change (⟨x, hx⟩ ∈ CY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qc (profCols pairSrc) O.r O.a) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qc_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hcols]
    rcases hst with h3 | h9
    · rw [h3]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · rw [h9]; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  · ext ⟨x, hx⟩
    have := h.2.2 x hx
    change (⟨x, hx⟩ ∈ IY ↔ O.a (k + 1) + x ∈
      window (OccFlags.Qr (profRows pairSrc) O.r O.e) (O.a (k + 1)) (O.e k + 1)) at this
    rw [O.flags.window_Qr_iff hk] at this
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    rw [this, hrows]
    rcases hst with h3 | h9
    · rw [h3] at hs ⊢; simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · rw [h9] at hs ⊢; simp only [Finset.mem_insert, Finset.mem_singleton]; omega

/-- All child boards of an occurrence of the source are equal. -/
theorem pairSrc_childBoard_eq {f : Lambda} (O : ProfileOcc pairSrc f 5) {k k' : ℕ}
    (hk : k < O.r) (hk' : k' < O.r)
    {LY LY' : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY CY' IY' : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) (h' : IsChildBoard O.mate k' LY' CY' IY') :
    LY = LY' := by
  obtain ⟨e1, e2⟩ := pairSrc_childSel O hk h
  obtain ⟨e1', e2'⟩ := pairSrc_childSel O hk' h'
  have h2 : IsPaddedInverse (mulMat 5 jtSeries) LY' CY IY := by
    rw [e1, e2, ← e1', ← e2']; exact h'.1
  exact h.1.unique h2


theorem mem_imgCol {n : ℕ} (P : Profile n) (x : Fin (Prof.span P + 1)) :
    x ∈ Finset.univ.image (Prof.properCol P) ↔ (x : ℕ) ∈ profCols P := by
  rw [mem_profCols_iff]
  simp [Finset.mem_image, Fin.ext_iff]

theorem mem_imgRow {n : ℕ} (P : Profile n) (x : Fin (Prof.span P + 1)) :
    x ∈ Finset.univ.image (Prof.properRow P) ↔ (x : ℕ) ∈ profRows P := by
  rw [mem_profRows_iff]
  simp [Finset.mem_image, Fin.ext_iff]

/-- The weak heights of the proper flags of the source at the ends of the cells and of the end
window. -/
theorem pairSrc_hAt : hAt (profRows pairSrc, profCols pairSrc) (5 + 1) = 1 ∧
    hAt (profRows pairSrc, profCols pairSrc) (11 + 1) = 1 ∧
    hAt (profRows pairSrc, profCols pairSrc) (14 + 1) = 0 ∧
    hAt (profRows pairSrc, profCols pairSrc) (17 + 1) = 0 := by
  rw [pairSrc_rows, pairSrc_cols]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem pairSrc_height (k : ℕ) (hk : k < 20) :
    hAt (profRows pairSrc, profCols pairSrc) (k + 1) = heightB pairSrc.cells k - 1 :=
  hAt_eq_heightB pairSrc (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (by rw [pairSrc_span]; exact hk)

/-- Each child board of the source has the cut at `3 = w + 1 = p`. -/
theorem pairSrc_childCuts {f : Lambda} (O : ProfileOcc pairSrc f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) : IsCut LY 3 := by
  have hs := O.e_eq k hk
  have hst := pairSrc_start O hk
  have hc := O.flags.comp k hk
  refine childBoard_isCut_of_height O hk h (by norm_num) (by norm_num) ?_
  have hb : O.e k < Prof.span pairSrc := by rw [pairSrc_span]; omega
  rw [heightB_compProfile pairSrc hc hb (j := 3 - 1) (by omega)]
  obtain ⟨h6, h12, -, -⟩ := pairSrc_hAt
  rcases hst with h3 | h9
  · have := pairSrc_height 5 (by norm_num)
    rw [h3]; norm_num; omega
  · have := pairSrc_height 11 (by norm_num)
    rw [h9]; norm_num; omega

/-- The proper board of the source has the cuts at the end window `15`, `18`, and its turn at `3`
and `6`. -/
theorem pairSrc_parentCuts :
    IsCut (Prof.properPaddedInverse pairSrc) 15 ∧ IsCut (Prof.properPaddedInverse pairSrc) 18 ∧
    IsCut (antiT (Prof.properPaddedInverse pairSrc)) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse pairSrc)) 6 := by
  obtain ⟨-, -, h15, h18⟩ := pairSrc_hAt
  have c15 : IsCut (Prof.properPaddedInverse pairSrc) 15 := by
    refine isCut_properPadded_generic pairSrc (by norm_num) (by rw [pairSrc_span]; norm_num) ?_
    have := pairSrc_height 14 (by norm_num)
    show heightB pairSrc.cells 14 = 1
    omega
  have c18 : IsCut (Prof.properPaddedInverse pairSrc) 18 := by
    refine isCut_properPadded_generic pairSrc (by norm_num) (by rw [pairSrc_span]; norm_num) ?_
    have := pairSrc_height 17 (by norm_num)
    show heightB pairSrc.cells 17 = 1
    omega
  refine ⟨c15, c18, isCut_antiT_of _ ?_, isCut_antiT_of _ ?_⟩
  · have e : Prof.span pairSrc + 1 - 3 = 18 := by rw [pairSrc_span]
    rw [e]; exact c18
  · have e : Prof.span pairSrc + 1 - 6 = 15 := by rw [pairSrc_span]
    rw [e]; exact c15


theorem posSet_imgCol {n : ℕ} (P : Profile n) {c : ℕ} (hc : c < Prof.span P + 1) :
    c ∈ posSet (Finset.univ.image (Prof.properCol P)) ↔ c ∈ profCols P := by
  simp only [posSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hm⟩ => (mem_imgCol P _).1 hm, fun hm => ⟨hc, (mem_imgCol P ⟨c, hc⟩).2 hm⟩⟩

theorem posSet_imgRow {n : ℕ} (P : Profile n) {c : ℕ} (hc : c < Prof.span P + 1) :
    c ∈ posSet (Finset.univ.image (Prof.properRow P)) ↔ c ∈ profRows P := by
  simp only [posSet, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hm⟩ => (mem_imgRow P _).1 hm, fun hm => ⟨hc, (mem_imgRow P ⟨c, hc⟩).2 hm⟩⟩

/-- **`hcap` at the source**: the initial head of a child board agrees off the first row with the
head of the proper board at the end window `15`. -/
theorem pairSrc_hcap {f : Lambda} (O : ProfileOcc pairSrc f 5) {k : ℕ} (hk : k < O.r)
    {LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (h : IsChildBoard O.mate k LY CY IY) :
    InitialCap (Operators.blk (projOp 5 LY jtSeries) 0 0 (2 + 1))
      (Operators.blk (projOp (Prof.span pairSrc) (Prof.properPaddedInverse pairSrc) jtSeries)
        15 15 (2 + 1)) := by
  obtain ⟨e1, e2⟩ := pairSrc_childSel O hk h
  obtain ⟨c15, c18, -, -⟩ := pairSrc_parentCuts
  have hsp : Prof.span pairSrc = 20 := pairSrc_span
  have hw₁ : 15 + (2 + 1) ≤ Prof.span pairSrc + 1 := by rw [hsp]; norm_num
  have hw₂ : 0 + (2 + 1) ≤ 5 + 1 := by norm_num
  refine hcap_of_sel pairSrc h.1 (ischild_zero_last O.mate hk h).1 hw₁ hw₂ c15 c18
    (pairSrc_childCuts O hk h) ?_ ?_ ?_ ?_
  · intro c hc
    rw [posSet_imgCol pairSrc (by rw [hsp]; omega), pairSrc_cols, e1]
    simp only [posSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    interval_cases c <;> simp
  · intro c hc
    rw [posSet_imgRow pairSrc (by rw [hsp]; omega), pairSrc_rows, e2]
    simp only [posSet, Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq]
    interval_cases c <;> simp
  · intro j hj
    rw [Ribbon.mem_winSel_iff] at hj ⊢
    rw [e2] at hj
    rw [mem_imgRow, pairSrc_rows]
    fin_cases j <;> simp_all [winEmb]
  · intro j hj
    rw [Ribbon.mem_winSel_iff, mem_imgCol, pairSrc_cols] at hj
    rw [Finset.mem_insert, Ribbon.mem_winSel_iff, e1]
    fin_cases j <;> simp_all [winEmb]

end SkewRestorationClock.Cell
