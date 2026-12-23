/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairP4W2M6.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsPairP4M6Equal

/-!
# The `p = 4`, `w = 2`, span `26` pair: `Setting` and equal consecutive child boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

`n6Src`, `n6Mate` are profiles with `17` rows and span `26`, the composites of `markP4W2` (period
`4`, width `2`) with the outers of `WordsPairP4M6Setting`, `(4,4,3)/(2,1)` and `(4,3,2)/(1)`.  The
source has the positive components `[8, 14]`, `[16, 22]` of span `6 = p + w`, the mate `[4, 10]`,
`[12, 18]` with the same window minor.  `n6_setting` is `Windows.Setting 4 2 6` for the prime of
`[12, 18]`; `n6_setting_two` adds `S.O₂.r = 2` and `ParentCuts`; `n6_equal_cells` gives one child
board for both source occurrences.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell

def n6Src : Profile 16 where
  r := ![2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 2, 2]
  g := ![0, 0, 2, 1, 2, 2, 0, 2, 1, 2, 2, 0, 1, 0, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def n6Mate : Profile 16 where
  r := ![2, 1, 2, 2, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2]
  g := ![0, 0, 1, 0, 0, 2, 1, 2, 2, 0, 2, 1, 2, 2, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem n6Src_composite :
    SkewGluing.normalize n6Src.cells = SkewGluing.normalize (markP4W2.compose m6SrcOuter) := by
  decide +kernel

theorem n6Mate_composite :
    SkewGluing.normalize n6Mate.cells = SkewGluing.normalize (markP4W2.compose m6MateOuter) := by
  decide +kernel

/-- **The skew Schur functions of the source and the mate are equal.** -/
theorem n6Schur : n6Src.schur = n6Mate.schur := by
  have h1 : cellSchur n6Src.cells = cellSchur (markP4W2.compose m6SrcOuter) := by
    rw [← cellSchur_normalize n6Src.cells, n6Src_composite, cellSchur_normalize]
  have h2 : cellSchur n6Mate.cells = cellSchur (markP4W2.compose m6MateOuter) := by
    rw [← cellSchur_normalize n6Mate.cells, n6Mate_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq markP4W2_legal m6_outers.1 m6_outers.2.1 m6_outer_cellSchur
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

theorem n6_xi_zero : n6Src.xi 0 = n6Mate.xi 0 := by decide +kernel

theorem n6Src_span : Prof.span n6Src = 26 := by decide +kernel
theorem n6Mate_span : Prof.span n6Mate = 26 := by decide +kernel

theorem n6Mate_rows :
    profRows n6Mate = {2, 3, 6, 7, 8, 10, 11, 14, 15, 16, 18, 19, 20, 22, 23, 24} := by
  decide +kernel

theorem n6Mate_cols :
    profCols n6Mate = {1, 3, 4, 5, 7, 8, 11, 12, 13, 15, 16, 19, 20, 21, 23, 24} := by
  decide +kernel

theorem n6Mate_comp1 : IsPosComp (profRows n6Mate, profCols n6Mate) 4 10 := by
  rw [n6Mate_rows, n6Mate_cols, isPosComp_iff_bdd]; decide +kernel

theorem n6Mate_comp2 : IsPosComp (profRows n6Mate, profCols n6Mate) 12 18 := by
  rw [n6Mate_rows, n6Mate_cols, isPosComp_iff_bdd]; decide +kernel

theorem n6Src_hv : ∃ v, markP4W2.compose m6SrcOuter = translate v n6Src.cells :=
  exists_translate_of_normalize_eq n6Src_composite.symm

theorem n6Mate_hv : ∃ v, markP4W2.compose m6MateOuter = translate v n6Mate.cells :=
  exists_translate_of_normalize_eq n6Mate_composite.symm

theorem n6_largeHeights_src : LargeHeights (markP4W2.compose m6SrcOuter) 4 2 26 :=
  largeHeights_of_key (by decide +kernel)

/-- Every occurrence of span `5` in the source satisfies the divisibility of a `Setting` for
`p = 4`, `w = 1` (from `LargeHeights`; no `GridBase`). -/
theorem n6Src_hsrc (O : ProfileOcc n6Src (compProfile n6Mate_comp2).schur 6) :
    ∀ j, j ≤ O.r → ((4 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 2) :=
  hsrc_of_largeHeights (w := 2) (M := 6) markP4W2_legal markP4W2_period markP4W2_width
    (by norm_num) m6_outers.1 m6_outers.2.2.1 n6Src_hv
    (by rw [n6Src_span]; exact n6_largeHeights_src) (by norm_num) (by norm_num) O

/-- **The `Setting` of the pair**: `p = 4`, `w = 1`, span `5`, prime the Schur function of the
component `[12, 17]` of the mate. -/
theorem n6_setting :
    ∃ S : Windows.Setting 4 2 6 (compProfile n6Mate_comp2).schur n6Src n6Mate,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 12) ∧
      ∀ A', IsPosComp (profRows n6Mate, profCols n6Mate) A' (A' + 6) →
        bd toep (window (profRows n6Mate) A' (A' + 6 + 1))
          (window (profCols n6Mate) A' (A' + 6 + 1)) = (compProfile n6Mate_comp2).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) n6Schur (properDet_eq_of_schur_eq n6Schur n6_xi_zero)
    n6Mate_comp2 (by norm_num) (by norm_num) n6Src_hsrc

theorem n6Mate_win1_rows : window (profRows n6Mate) 4 (4 + 6 + 1) = {6, 7, 8, 10} := by
  rw [n6Mate_rows]; decide +kernel

theorem n6Mate_win1_cols : window (profCols n6Mate) 4 (4 + 6 + 1) = {4, 5, 7, 8} := by
  rw [n6Mate_cols]; decide +kernel

theorem n6Mate_win2_rows : window (profRows n6Mate) 12 (12 + 6 + 1) = {14, 15, 16, 18} := by
  rw [n6Mate_rows]; decide +kernel

theorem n6Mate_win2_cols : window (profCols n6Mate) 12 (12 + 6 + 1) = {12, 13, 15, 16} := by
  rw [n6Mate_cols]; decide +kernel

/-- The window minors of the two components of the mate agree. -/
theorem n6_minor_eq : bd toep (window (profRows n6Mate) 4 (4 + 6 + 1))
    (window (profCols n6Mate) 4 (4 + 6 + 1)) = (compProfile n6Mate_comp2).schur := by
  rw [compProfile_schur, show (18 : ℕ) + 1 = 12 + 6 + 1 from rfl, n6Mate_win1_rows,
    n6Mate_win1_cols, n6Mate_win2_rows, n6Mate_win2_cols]
  have := Grid.bd_toep_shift ({6, 7, 8, 10} : Finset ℕ) {4, 5, 7, 8} (by decide) 8
  rw [← this]; congr 1

/-- The mate occurrence of the `Setting` has `r = 2`. -/
theorem n6_mate_occ_two {f : Lambda} (O : ProfileOcc n6Mate f 6)
    (h2 : ∃ i, i < O.r ∧ O.a (i + 1) = 12) (h1 : ∃ i, i < O.r ∧ O.a (i + 1) = 4) :
    O.r = 2 := by
  have key : ∀ i, i < O.r → O.a (i + 1) = 4 ∨ O.a (i + 1) = 12 := by
    intro i hi
    have hc := O.flags.comp i hi
    have ei := O.e_eq i hi
    have ha1 : 1 ≤ O.a (i + 1) := cols_pos n6Mate (O.flags.a_mem hi).1
    have hb : O.e i < Prof.span n6Mate := rows_lt_span n6Mate (posComp_b hc).1
    obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp n6Mate
      (B := markP4W2.compose m6MateOuter) n6Mate_hv ha1 hb hc
    rw [ei] at hb hend hpos
    rw [n6Mate_span] at hb
    have hU : ∀ a < 26, (1 ≤ a ∧ heightB (markP4W2.compose m6MateOuter) (a - 1) = 1 ∧
        heightB (markP4W2.compose m6MateOuter) (a + 6) = 1 ∧
        ∀ j < a + 6, a ≤ j → 2 ≤ heightB (markP4W2.compose m6MateOuter) j) → a = 4 ∨ a = 12 := by
      decide +kernel
    exact hU _ (by omega) ⟨ha1, h0, hend, fun j hj1 hj2 => hpos j hj2 hj1⟩
  obtain ⟨i2, hi2, ha2⟩ := h2
  obtain ⟨i1, hi1, ha1⟩ := h1
  by_contra hne
  have hr : O.r ≤ 1 ∨ 3 ≤ O.r := by omega
  rcases hr with hr | hr
  · have : i1 = 0 := by omega
    have : i2 = 0 := by omega
    subst_vars; omega
  · have e1 : O.a 1 = 4 ∨ O.a 1 = 12 := key 0 (by omega)
    have e2 : O.a 2 = 4 ∨ O.a 2 = 12 := key 1 (by omega)
    have e3 : O.a 3 = 4 ∨ O.a 3 = 12 := key 2 (by omega)
    have l1 : O.a 1 < O.a 2 := O.flags.a_inc 0 (by omega)
    have l2 : O.a 2 < O.a 3 := O.flags.a_inc 1 (by omega)
    omega

/-- **`ParentCuts` of the `Setting`**, with two occurrences. -/
theorem n6_parentCuts {f : Lambda} (S : Windows.Setting 4 2 6 f n6Src n6Mate)
    (hr : S.O₂.r = 2) (h2 : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 12)
    (h1 : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 4) : S.ParentCuts := by
  obtain ⟨i2, hi2, ha2⟩ := h2
  obtain ⟨i1, hi1, ha1⟩ := h1
  have l1 : S.O₂.a 1 < S.O₂.a 2 := S.O₂.flags.a_inc 0 (by omega)
  have hA2 : S.O₂.a 2 = 12 := by
    have hc : i2 = 0 ∨ i2 = 1 := by omega
    have hd : i1 = 0 ∨ i1 = 1 := by omega
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
  have he : S.O₂.e 1 = 18 := by rw [S.O₂.e_eq 1 (by omega), hA2]
  refine ⟨by norm_num, by rw [n6Mate_span]; norm_num, ?_, ?_, ?_⟩
  · unfold Bal below; decide +kernel
  · unfold Bal below; decide +kernel
  · rw [hr, he, n6Mate_span]; norm_num

/-- **A `Setting` with two equal-span occurrences in the mate**, and its `ParentCuts`. -/
theorem n6_setting_two :
    ∃ S : Windows.Setting 4 2 6 (compProfile n6Mate_comp2).schur n6Src n6Mate,
      S.O₂.r = 2 ∧ S.ParentCuts := by
  obtain ⟨S, h2, hmax⟩ := n6_setting
  have h1 := hmax 4 n6Mate_comp1 n6_minor_eq
  have hr := n6_mate_occ_two S.O₂ h2 h1
  exact ⟨S, hr, n6_parentCuts S hr h2 h1⟩


theorem n6Src_rows :
    profRows n6Src = {2, 3, 4, 6, 7, 10, 11, 12, 14, 15, 18, 19, 20, 22, 23, 24} := by
  decide +kernel

theorem n6Src_cols :
    profCols n6Src = {1, 3, 4, 5, 7, 8, 9, 11, 12, 15, 16, 17, 19, 20, 23, 24} := by
  decide +kernel

theorem n6Src_comp1 : IsPosComp (profRows n6Src, profCols n6Src) 8 14 := by
  rw [n6Src_rows, n6Src_cols, isPosComp_iff_bdd]; decide +kernel

theorem n6Src_comp2 : IsPosComp (profRows n6Src, profCols n6Src) 16 22 := by
  rw [n6Src_rows, n6Src_cols, isPosComp_iff_bdd]; decide +kernel

theorem n6Src_win1_rows : window (profRows n6Src) 8 (8 + 6 + 1) = {10, 11, 12, 14} := by
  rw [n6Src_rows]; decide +kernel

theorem n6Src_win1_cols : window (profCols n6Src) 8 (8 + 6 + 1) = {8, 9, 11, 12} := by
  rw [n6Src_cols]; decide +kernel

theorem n6Src_win2_rows : window (profRows n6Src) 16 (16 + 6 + 1) = {18, 19, 20, 22} := by
  rw [n6Src_rows]; decide +kernel

theorem n6Src_win2_cols : window (profCols n6Src) 16 (16 + 6 + 1) = {16, 17, 19, 20} := by
  rw [n6Src_cols]; decide +kernel

/-- The window minors of the two components of the source agree. -/
theorem n6Src_minor_eq : bd toep (window (profRows n6Src) 16 (16 + 6 + 1))
    (window (profCols n6Src) 16 (16 + 6 + 1)) = (compProfile n6Src_comp1).schur := by
  rw [compProfile_schur, show (14 : ℕ) + 1 = 8 + 6 + 1 from rfl, n6Src_win1_rows,
    n6Src_win1_cols, n6Src_win2_rows, n6Src_win2_cols]
  have := Grid.bd_toep_shift ({10, 11, 12, 14} : Finset ℕ) {8, 9, 11, 12} (by decide) 8
  rw [← this]; congr 1

/-- A maximal `ProfileOcc` of the source has two occurrences, at `8` and `16`. -/
theorem n6Src_profileOcc :
    ∃ O : ProfileOcc n6Src (compProfile n6Src_comp1).schur 6, O.r = 2 ∧ O.a 1 = 8 ∧ O.a 2 = 16 := by
  obtain ⟨O, ⟨i, hi, hai⟩, hmax⟩ := Grid.profileOcc_of_flags n6Src n6Src_comp1
  have h2 := hmax 16 n6Src_comp2 n6Src_minor_eq
  obtain ⟨j, hj, haj⟩ := h2
  have key : ∀ i, i < O.r → O.a (i + 1) = 8 ∨ O.a (i + 1) = 16 := by
    intro i hi
    have hc := O.flags.comp i hi
    have ei := O.e_eq i hi
    have ha1 : 1 ≤ O.a (i + 1) := cols_pos n6Src (O.flags.a_mem hi).1
    have hb : O.e i < Prof.span n6Src := rows_lt_span n6Src (posComp_b hc).1
    obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp n6Src
      (B := markP4W2.compose m6SrcOuter) n6Src_hv ha1 hb hc
    rw [ei] at hb hend hpos
    rw [n6Src_span] at hb
    have hU : ∀ a < 26, (1 ≤ a ∧ heightB (markP4W2.compose m6SrcOuter) (a - 1) = 1 ∧
        heightB (markP4W2.compose m6SrcOuter) (a + 6) = 1 ∧
        ∀ j < a + 6, a ≤ j → 2 ≤ heightB (markP4W2.compose m6SrcOuter) j) → a = 8 ∨ a = 16 := by
      decide +kernel
    exact hU _ (by omega) ⟨ha1, h0, hend, fun j hj1 hj2 => hpos j hj2 hj1⟩
  have hr : O.r = 2 := by
    by_contra hne
    rcases (by omega : O.r ≤ 1 ∨ 3 ≤ O.r) with h | h
    · have : i = 0 := by omega
      have : j = 0 := by omega
      subst_vars; omega
    · have e1 : O.a 1 = 8 ∨ O.a 1 = 16 := key 0 (by omega)
      have e2 : O.a 2 = 8 ∨ O.a 2 = 16 := key 1 (by omega)
      have e3 : O.a 3 = 8 ∨ O.a 3 = 16 := key 2 (by omega)
      have l1 : O.a 1 < O.a 2 := O.flags.a_inc 0 (by omega)
      have l2 : O.a 2 < O.a 3 := O.flags.a_inc 1 (by omega)
      omega
  have e1 : O.a 1 = 8 ∨ O.a 1 = 16 := key 0 (by omega)
  have e2 : O.a 2 = 8 ∨ O.a 2 = 16 := key 1 (by omega)
  have l1 : O.a 1 < O.a 2 := O.flags.a_inc 0 (by omega)
  exact ⟨O, hr, by omega, by omega⟩

/-- The outer bits of `m6SrcOuter` at the cells `2`, `4` (and `3`, `5`) agree. -/
theorem n6_hports :
    (wordX m6SrcOuter 2 = wordX m6SrcOuter 4 ∧ wordY m6SrcOuter 2 = wordY m6SrcOuter 4) ∧
    (wordX m6SrcOuter 3 = wordX m6SrcOuter 5 ∧ wordY m6SrcOuter 3 = wordY m6SrcOuter 5) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide +kernel

/-- **`OccOnGrid` of every occurrence of span `5` of the source.** -/
theorem n6Src_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 4 + 2) (O : ProfileOcc n6Src f s) :
    OccOnGrid O 4 6 :=
  occOnGrid_of_largeHeights n6Src_hv (by rw [n6Src_span])
    (by rw [n6Src_span]; exact n6_largeHeights_src) hs O

/-- **Equal consecutive child boards at the pair** for an occurrence with starts `8`, `16`. -/
theorem n6_equal_of_occ {f : Lambda} (O : ProfileOcc n6Src f 6) (hr : 2 ≤ O.r)
    (h1 : O.a 1 = 8) (h2 : O.a 2 = 16)
    {LYl LYr : Matrix (Fin (6 + 1)) (Fin (6 + 1)) LambdaField}
    {CYl IYl CYr IYr : Finset (Fin (6 + 1))}
    (hl : IsChildBoard O.mate 0 LYl CYl IYl) (hr' : IsChildBoard O.mate 1 LYr CYr IYr) :
    LYl = LYr := by
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases markP4W2_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP4W2_legal hph0
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  exact equalSourceCells_composite_of_onGrid (ω := markP4W2) markP4W2_legal markP4W2_period
    (by norm_num) hph0 m6_outers.1 m6_outers.2.2.1 n6Src_hv
    (by rw [markP4W2_width]) O (n6Src_occOnGrid rfl O) (k := 0) (by omega)
    (fun i i' hi hi' => by
      simp only [zero_add] at hi hi'
      have e1 : i = 2 := by omega
      have e2 : i' = 4 := by omega
      subst e1 e2; exact n6_hports) hl hr'

/-- The primes of the source component `[8, 13]` and the mate component `[12, 17]` agree. -/
theorem n6Src_f : (compProfile n6Src_comp1).schur = (compProfile n6Mate_comp2).schur := by
  rw [compProfile_schur, compProfile_schur, show (14 : ℕ) + 1 = 8 + 6 + 1 from rfl,
    show (18 : ℕ) + 1 = 12 + 6 + 1 from rfl, n6Src_win1_rows, n6Src_win1_cols, n6Mate_win2_rows,
    n6Mate_win2_cols]
  have h4 := Grid.bd_toep_shift ({6, 7, 8, 10} : Finset ℕ) {4, 5, 7, 8} (by decide) 4
  have h8 := Grid.bd_toep_shift ({6, 7, 8, 10} : Finset ℕ) {4, 5, 7, 8} (by decide) 8
  have e4 : (({6, 7, 8, 10} : Finset ℕ).image fun x => x + 4) = {10, 11, 12, 14} := by
    decide +kernel
  have e4' : (({4, 5, 7, 8} : Finset ℕ).image fun x => x + 4) = {8, 9, 11, 12} := by
    decide +kernel
  have e8 : (({6, 7, 8, 10} : Finset ℕ).image fun x => x + 8) = {14, 15, 16, 18} := by
    decide +kernel
  have e8' : (({4, 5, 7, 8} : Finset ℕ).image fun x => x + 8) = {12, 13, 15, 16} := by
    decide +kernel
  rw [e4, e4'] at h4
  rw [e8, e8'] at h8
  rw [h4, h8]

/-- **Equal consecutive child boards at the pair, with the boards existing.**  The source has an
occurrence `O` of the prime of the `Setting` with `r = 2`, and a single board `LY` is the child
board of both occurrences (`k = 0`, `k = 1`). -/
theorem n6_equal_cells :
    ∃ O : ProfileOcc n6Src (compProfile n6Mate_comp2).schur 6, O.r = 2 ∧
      ∃ (LY : Matrix (Fin (6 + 1)) (Fin (6 + 1)) LambdaField)
        (CYl IYl CYr IYr : Finset (Fin (6 + 1))),
        IsChildBoard O.mate 0 LY CYl IYl ∧ IsChildBoard O.mate 1 LY CYr IYr := by
  obtain ⟨S, -⟩ := n6_setting
  have hO : ∃ O : ProfileOcc n6Src (compProfile n6Mate_comp2).schur 6,
      O.r = 2 ∧ O.a 1 = 8 ∧ O.a 2 = 16 := by
    rw [← n6Src_f]; exact n6Src_profileOcc
  obtain ⟨O, hr, h1a, h2a⟩ := hO
  obtain ⟨LY0, CY0, IY0, h0⟩ := child_board_sel O.mate (by norm_num) (k := 0)
    (show 0 < O.r by omega) S.hd
    (O.mate_occ_eq (show 0 < O.r by omega))
  obtain ⟨LY1, CY1, IY1, h1⟩ := child_board_sel O.mate (by norm_num) (k := 1)
    (show 1 < O.r by omega) S.hd
    (O.mate_occ_eq (show 1 < O.r by omega))
  have h0' : IsChildBoard O.mate 0 LY0 CY0 IY0 := h0
  have h1' : IsChildBoard O.mate 1 LY1 CY1 IY1 := h1
  have heq := n6_equal_of_occ O (by omega) h1a h2a h0' h1'
  exact ⟨O, hr, LY0, CY0, IY0, CY1, IY1, h0', heq ▸ h1'⟩

end SkewRestorationClock.Strip
