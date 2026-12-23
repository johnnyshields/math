/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairP4M6Equal.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsPairP4M6Setting
import SkewRestorationClock.Strip.WordsCellCuts

/-!
# Equal consecutive child boards at the `p = 4`, `w = 1`, span `25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

The source profile `m6Src` has the positive components `[8, 13]`, `[16, 21]` of span `5`, with the
same window minor, so a maximal `ProfileOcc` has `r = 2` (`m6Src_profileOcc`).  Its starts are `8`
and `16`, grid positions `2 p`, `4 p` (`m6Src_occ_starts`, `m6Src_occOnGrid`); the outer bits of
`m6SrcOuter` at the two cells agree (`m6_hports`).  `m6_equal_of_occ` applies
`equalSourceCells_composite_of_onGrid`: the two child boards of the source occurrence are equal;
`m6_equal_cells` shows that child boards exist (`child_board_sel`, `S.hd`) for the `Setting` prime.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell

theorem m6Src_rows :
    profRows m6Src = {1, 2, 4, 5, 6, 9, 10, 12, 13, 14, 17, 18, 20, 21, 22, 24} := by
  decide +kernel

theorem m6Src_cols :
    profCols m6Src = {1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16, 17, 18, 20, 22, 24} := by
  decide +kernel

theorem m6Src_comp1 : IsPosComp (profRows m6Src, profCols m6Src) 8 13 := by
  rw [m6Src_rows, m6Src_cols, isPosComp_iff_bdd]; decide +kernel

theorem m6Src_comp2 : IsPosComp (profRows m6Src, profCols m6Src) 16 21 := by
  rw [m6Src_rows, m6Src_cols, isPosComp_iff_bdd]; decide +kernel

theorem m6Src_win1_rows : window (profRows m6Src) 8 (8 + 5 + 1) = {9, 10, 12, 13} := by
  rw [m6Src_rows]; decide +kernel

theorem m6Src_win1_cols : window (profCols m6Src) 8 (8 + 5 + 1) = {8, 9, 10, 12} := by
  rw [m6Src_cols]; decide +kernel

theorem m6Src_win2_rows : window (profRows m6Src) 16 (16 + 5 + 1) = {17, 18, 20, 21} := by
  rw [m6Src_rows]; decide +kernel

theorem m6Src_win2_cols : window (profCols m6Src) 16 (16 + 5 + 1) = {16, 17, 18, 20} := by
  rw [m6Src_cols]; decide +kernel

/-- The window minors of the two components of the source agree. -/
theorem m6Src_minor_eq : bd toep (window (profRows m6Src) 16 (16 + 5 + 1))
    (window (profCols m6Src) 16 (16 + 5 + 1)) = (compProfile m6Src_comp1).schur := by
  rw [compProfile_schur, show (13 : ℕ) + 1 = 8 + 5 + 1 from rfl, m6Src_win1_rows,
    m6Src_win1_cols, m6Src_win2_rows, m6Src_win2_cols]
  have := Grid.bd_toep_shift ({9, 10, 12, 13} : Finset ℕ) {8, 9, 10, 12} (by decide) 8
  rw [← this]; congr 1

/-- A maximal `ProfileOcc` of the source has two occurrences, at `8` and `16`. -/
theorem m6Src_profileOcc :
    ∃ O : ProfileOcc m6Src (compProfile m6Src_comp1).schur 5, O.r = 2 ∧ O.a 1 = 8 ∧ O.a 2 = 16 := by
  obtain ⟨O, ⟨i, hi, hai⟩, hmax⟩ := Grid.profileOcc_of_flags m6Src m6Src_comp1
  have h2 := hmax 16 m6Src_comp2 m6Src_minor_eq
  obtain ⟨j, hj, haj⟩ := h2
  have key : ∀ i, i < O.r → O.a (i + 1) = 8 ∨ O.a (i + 1) = 16 := by
    intro i hi
    have hc := O.flags.comp i hi
    have ei := O.e_eq i hi
    have ha1 : 1 ≤ O.a (i + 1) := cols_pos m6Src (O.flags.a_mem hi).1
    have hb : O.e i < Prof.span m6Src := rows_lt_span m6Src (posComp_b hc).1
    obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp m6Src
      (B := markP4W1.compose m6SrcOuter) m6Src_hv ha1 hb hc
    rw [ei] at hb hend hpos
    rw [m6Src_span] at hb
    have hU : ∀ a < 25, (1 ≤ a ∧ heightB (markP4W1.compose m6SrcOuter) (a - 1) = 1 ∧
        heightB (markP4W1.compose m6SrcOuter) (a + 5) = 1 ∧
        ∀ j < a + 5, a ≤ j → 2 ≤ heightB (markP4W1.compose m6SrcOuter) j) → a = 8 ∨ a = 16 := by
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
theorem m6_hports :
    (wordX m6SrcOuter 2 = wordX m6SrcOuter 4 ∧ wordY m6SrcOuter 2 = wordY m6SrcOuter 4) ∧
    (wordX m6SrcOuter 3 = wordX m6SrcOuter 5 ∧ wordY m6SrcOuter 3 = wordY m6SrcOuter 5) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> decide +kernel

/-- **`OccOnGrid` of every occurrence of span `5` of the source.** -/
theorem m6Src_occOnGrid {f : Lambda} {s : ℕ} (hs : s = 4 + 1) (O : ProfileOcc m6Src f s) :
    OccOnGrid O 4 6 :=
  occOnGrid_of_largeHeights m6Src_hv (by rw [m6Src_span])
    (by rw [m6Src_span]; exact m6_largeHeights_src) hs O

/-- **Equal consecutive child boards at the pair** for an occurrence with starts `8`, `16`. -/
theorem m6_equal_of_occ {f : Lambda} (O : ProfileOcc m6Src f 5) (hr : 2 ≤ O.r)
    (h1 : O.a 1 = 8) (h2 : O.a 2 = 16)
    {LYl LYr : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField}
    {CYl IYl CYr IYr : Finset (Fin (5 + 1))}
    (hl : IsChildBoard O.mate 0 LYl CYl IYl) (hr' : IsChildBoard O.mate 1 LYr CYr IYr) :
    LYl = LYr := by
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases markP4W1_legal
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts markP4W1_legal hph0
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  exact equalSourceCells_composite_of_onGrid (ω := markP4W1) markP4W1_legal markP4W1_period
    (by norm_num) hph0 m6_outers.1 m6_outers.2.2.1 m6Src_hv
    (by rw [markP4W1_width]) O (m6Src_occOnGrid rfl O) (k := 0) (by omega)
    (fun i i' hi hi' => by
      simp only [zero_add] at hi hi'
      have e1 : i = 2 := by omega
      have e2 : i' = 4 := by omega
      subst e1 e2; exact m6_hports) hl hr'

/-- The primes of the source component `[8, 13]` and the mate component `[12, 17]` agree. -/
theorem m6Src_f : (compProfile m6Src_comp1).schur = (compProfile m6Mate_comp2).schur := by
  rw [compProfile_schur, compProfile_schur, show (13 : ℕ) + 1 = 8 + 5 + 1 from rfl,
    show (17 : ℕ) + 1 = 12 + 5 + 1 from rfl, m6Src_win1_rows, m6Src_win1_cols, m6Mate_win2_rows,
    m6Mate_win2_cols]
  have h4 := Grid.bd_toep_shift ({5, 6, 8, 9} : Finset ℕ) {4, 5, 6, 8} (by decide) 4
  have h8 := Grid.bd_toep_shift ({5, 6, 8, 9} : Finset ℕ) {4, 5, 6, 8} (by decide) 8
  have e4 : (({5, 6, 8, 9} : Finset ℕ).image fun x => x + 4) = {9, 10, 12, 13} := by decide +kernel
  have e4' : (({4, 5, 6, 8} : Finset ℕ).image fun x => x + 4) = {8, 9, 10, 12} := by decide +kernel
  have e8 : (({5, 6, 8, 9} : Finset ℕ).image fun x => x + 8) = {13, 14, 16, 17} := by decide +kernel
  have e8' : (({4, 5, 6, 8} : Finset ℕ).image fun x => x + 8) = {12, 13, 14, 16} := by
    decide +kernel
  rw [e4, e4'] at h4
  rw [e8, e8'] at h8
  rw [h4, h8]

/-- **Equal consecutive child boards at the pair, with the boards existing.**  The source has an
occurrence `O` of the prime of the `Setting` with `r = 2`, and a single board `LY` is the child
board of both occurrences (`k = 0`, `k = 1`). -/
theorem m6_equal_cells :
    ∃ O : ProfileOcc m6Src (compProfile m6Mate_comp2).schur 5, O.r = 2 ∧
      ∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
        (CYl IYl CYr IYr : Finset (Fin (5 + 1))),
        IsChildBoard O.mate 0 LY CYl IYl ∧ IsChildBoard O.mate 1 LY CYr IYr := by
  obtain ⟨S, -⟩ := m6_setting
  have hO : ∃ O : ProfileOcc m6Src (compProfile m6Mate_comp2).schur 5,
      O.r = 2 ∧ O.a 1 = 8 ∧ O.a 2 = 16 := by
    rw [← m6Src_f]; exact m6Src_profileOcc
  obtain ⟨O, hr, h1a, h2a⟩ := hO
  obtain ⟨LY0, CY0, IY0, h0⟩ := child_board_sel O.mate (by norm_num) (k := 0)
    (show 0 < O.r by omega) S.hd
    (O.mate_occ_eq (show 0 < O.r by omega))
  obtain ⟨LY1, CY1, IY1, h1⟩ := child_board_sel O.mate (by norm_num) (k := 1)
    (show 1 < O.r by omega) S.hd
    (O.mate_occ_eq (show 1 < O.r by omega))
  have h0' : IsChildBoard O.mate 0 LY0 CY0 IY0 := h0
  have h1' : IsChildBoard O.mate 1 LY1 CY1 IY1 := h1
  have heq := m6_equal_of_occ O (by omega) h1a h2a h0' h1'
  exact ⟨O, hr, LY0, CY0, IY0, CY1, IY1, h0', heq ▸ h1'⟩

end SkewRestorationClock.Strip
