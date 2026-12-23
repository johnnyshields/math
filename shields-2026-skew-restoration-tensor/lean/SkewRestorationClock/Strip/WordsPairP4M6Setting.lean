/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairP4M6Setting.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsPairP4W2Setting

/-!
# A `Setting` with two equal-span occurrences: `p = 4`, `w = 1`, span `25`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

`m6Src`, `m6Mate` are profiles with `17` rows and span `25`, the composites of `markP4W1` (period
`4`, width `1`) with the outers `(4,4,3)/(2,1)` and `(4,3,2)/(1)`, a half-turn pair.  The source
has the positive components `[8, 13]`, `[16, 21]` of span `5 = p + w`, the mate `[4, 9]`, `[12, 17]`
with the same window minor.  `m6_setting` is `Windows.Setting 4 1 5` for the prime of `[12, 17]`;
`m6_setting_two` adds `S.O₂.r = 2`; `hsrc` comes from `hsrc_of_largeHeights`.
`m6_parentCuts` verifies `ParentCuts`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell

/-- The source outer `(4,4,3)/(2,1)`. -/
def m6SrcOuter : Diagram := skewOf [4, 4, 3] [2, 1, 0]

/-- The mate outer `(4,3,2)/(1)`. -/
def m6MateOuter : Diagram := skewOf [4, 3, 2] [1, 0, 0]

theorem m6_outers : IsConnectedSkew m6SrcOuter ∧ IsConnectedSkew m6MateOuter ∧
    span m6SrcOuter = 6 ∧ span m6MateOuter = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

def m6Src : Profile 16 where
  r := ![1, 2, 2, 3, 3, 2, 3, 2, 3, 3, 2, 3, 1, 1, 2, 1, 1]
  g := ![0, 0, 1, 2, 1, 1, 0, 1, 2, 1, 1, 0, 0, 0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def m6Mate : Profile 16 where
  r := ![1, 2, 1, 1, 2, 2, 3, 3, 2, 3, 2, 3, 3, 2, 3, 1, 1]
  g := ![0, 0, 0, 0, 0, 1, 2, 1, 1, 0, 1, 2, 1, 1, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of the source outer. -/
def m6OutS : Profile 2 where
  r := ![2, 3, 3]
  g := ![1, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of the mate outer. -/
def m6OutM : Profile 2 where
  r := ![3, 3, 2]
  g := ![1, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem m6Src_composite :
    SkewGluing.normalize m6Src.cells = SkewGluing.normalize (markP4W1.compose m6SrcOuter) := by
  decide +kernel

theorem m6Mate_composite :
    SkewGluing.normalize m6Mate.cells = SkewGluing.normalize (markP4W1.compose m6MateOuter) := by
  decide +kernel

theorem m6OutS_normalize :
    SkewGluing.normalize m6OutS.cells = SkewGluing.normalize m6SrcOuter := by decide +kernel
theorem m6OutM_normalize :
    SkewGluing.normalize m6OutM.cells = SkewGluing.normalize m6MateOuter := by decide +kernel

theorem m6OutS_xi : ∀ i, m6OutS.xi i = ![6, 5, 3] i := by decide +kernel
theorem m6OutS_zeta : ∀ i, m6OutS.zeta i = ![4, 2, 0] i := by decide +kernel
theorem m6OutM_xi : ∀ i, m6OutM.xi i = ![6, 4, 2] i := by decide +kernel
theorem m6OutM_zeta : ∀ i, m6OutM.zeta i = ![3, 1, 0] i := by decide +kernel

/-- The outers have equal skew Schur functions (a `3 × 3` Jacobi--Trudi identity). -/
theorem m6_outer_schur : m6OutS.schur = m6OutM.schur := by
  unfold Profile.schur
  simp only [m6OutS_xi, m6OutS_zeta, m6OutM_xi, m6OutM_zeta]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem m6_outer_cellSchur : cellSchur m6SrcOuter = cellSchur m6MateOuter := by
  have h1 : cellSchur m6SrcOuter = m6OutS.schur := by
    rw [← cellSchur_normalize m6SrcOuter, ← m6OutS_normalize, cellSchur_normalize,
      cellSchur_cells]
  have h2 : cellSchur m6MateOuter = m6OutM.schur := by
    rw [← cellSchur_normalize m6MateOuter, ← m6OutM_normalize, cellSchur_normalize,
      cellSchur_cells]
  rw [h1, h2, m6_outer_schur]

/-- **The skew Schur functions of the source and the mate are equal.** -/
theorem m6Schur : m6Src.schur = m6Mate.schur := by
  have h1 : cellSchur m6Src.cells = cellSchur (markP4W1.compose m6SrcOuter) := by
    rw [← cellSchur_normalize m6Src.cells, m6Src_composite, cellSchur_normalize]
  have h2 : cellSchur m6Mate.cells = cellSchur (markP4W1.compose m6MateOuter) := by
    rw [← cellSchur_normalize m6Mate.cells, m6Mate_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq markP4W1_legal m6_outers.1 m6_outers.2.1 m6_outer_cellSchur
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

theorem m6_xi_zero : m6Src.xi 0 = m6Mate.xi 0 := by decide +kernel

theorem m6Src_span : Prof.span m6Src = 25 := by decide +kernel
theorem m6Mate_span : Prof.span m6Mate = 25 := by decide +kernel

theorem m6Mate_rows :
    profRows m6Mate = {1, 2, 5, 6, 8, 9, 10, 13, 14, 16, 17, 18, 20, 21, 22, 24} := by
  decide +kernel

theorem m6Mate_cols :
    profCols m6Mate = {1, 2, 4, 5, 6, 8, 10, 12, 13, 14, 16, 18, 20, 21, 22, 24} := by
  decide +kernel

theorem m6Mate_comp1 : IsPosComp (profRows m6Mate, profCols m6Mate) 4 9 := by
  rw [m6Mate_rows, m6Mate_cols, isPosComp_iff_bdd]; decide +kernel

theorem m6Mate_comp2 : IsPosComp (profRows m6Mate, profCols m6Mate) 12 17 := by
  rw [m6Mate_rows, m6Mate_cols, isPosComp_iff_bdd]; decide +kernel

theorem m6Src_hv : ∃ v, markP4W1.compose m6SrcOuter = translate v m6Src.cells :=
  exists_translate_of_normalize_eq m6Src_composite.symm

theorem m6Mate_hv : ∃ v, markP4W1.compose m6MateOuter = translate v m6Mate.cells :=
  exists_translate_of_normalize_eq m6Mate_composite.symm

theorem m6_largeHeights_src : LargeHeights (markP4W1.compose m6SrcOuter) 4 1 25 :=
  largeHeights_of_key (by decide +kernel)

/-- Every occurrence of span `5` in the source satisfies the divisibility of a `Setting` for
`p = 4`, `w = 1` (from `LargeHeights`; no `GridBase`). -/
theorem m6Src_hsrc (O : ProfileOcc m6Src (compProfile m6Mate_comp2).schur 5) :
    ∀ j, j ≤ O.r → ((4 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 1) :=
  hsrc_of_largeHeights (w := 1) (M := 6) markP4W1_legal markP4W1_period markP4W1_width
    (by norm_num) m6_outers.1 m6_outers.2.2.1 m6Src_hv
    (by rw [m6Src_span]; exact m6_largeHeights_src) (by norm_num) (by norm_num) O

/-- **The `Setting` of the pair**: `p = 4`, `w = 1`, span `5`, prime the Schur function of the
component `[12, 17]` of the mate. -/
theorem m6_setting :
    ∃ S : Windows.Setting 4 1 5 (compProfile m6Mate_comp2).schur m6Src m6Mate,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 12) ∧
      ∀ A', IsPosComp (profRows m6Mate, profCols m6Mate) A' (A' + 5) →
        bd toep (window (profRows m6Mate) A' (A' + 5 + 1))
          (window (profCols m6Mate) A' (A' + 5 + 1)) = (compProfile m6Mate_comp2).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) m6Schur (properDet_eq_of_schur_eq m6Schur m6_xi_zero)
    m6Mate_comp2 (by norm_num) (by norm_num) m6Src_hsrc

theorem m6Mate_win1_rows : window (profRows m6Mate) 4 (4 + 5 + 1) = {5, 6, 8, 9} := by
  rw [m6Mate_rows]; decide +kernel

theorem m6Mate_win1_cols : window (profCols m6Mate) 4 (4 + 5 + 1) = {4, 5, 6, 8} := by
  rw [m6Mate_cols]; decide +kernel

theorem m6Mate_win2_rows : window (profRows m6Mate) 12 (12 + 5 + 1) = {13, 14, 16, 17} := by
  rw [m6Mate_rows]; decide +kernel

theorem m6Mate_win2_cols : window (profCols m6Mate) 12 (12 + 5 + 1) = {12, 13, 14, 16} := by
  rw [m6Mate_cols]; decide +kernel

/-- The window minors of the two components of the mate agree. -/
theorem m6_minor_eq : bd toep (window (profRows m6Mate) 4 (4 + 5 + 1))
    (window (profCols m6Mate) 4 (4 + 5 + 1)) = (compProfile m6Mate_comp2).schur := by
  rw [compProfile_schur, show (17 : ℕ) + 1 = 12 + 5 + 1 from rfl, m6Mate_win1_rows,
    m6Mate_win1_cols, m6Mate_win2_rows, m6Mate_win2_cols]
  have := Grid.bd_toep_shift ({5, 6, 8, 9} : Finset ℕ) {4, 5, 6, 8} (by decide) 8
  rw [← this]; congr 1

/-- The mate occurrence of the `Setting` has `r = 2`. -/
theorem m6_mate_occ_two {f : Lambda} (O : ProfileOcc m6Mate f 5)
    (h2 : ∃ i, i < O.r ∧ O.a (i + 1) = 12) (h1 : ∃ i, i < O.r ∧ O.a (i + 1) = 4) :
    O.r = 2 := by
  have key : ∀ i, i < O.r → O.a (i + 1) = 4 ∨ O.a (i + 1) = 12 := by
    intro i hi
    have hc := O.flags.comp i hi
    have ei := O.e_eq i hi
    have ha1 : 1 ≤ O.a (i + 1) := cols_pos m6Mate (O.flags.a_mem hi).1
    have hb : O.e i < Prof.span m6Mate := rows_lt_span m6Mate (posComp_b hc).1
    obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp m6Mate
      (B := markP4W1.compose m6MateOuter) m6Mate_hv ha1 hb hc
    rw [ei] at hb hend hpos
    rw [m6Mate_span] at hb
    have hU : ∀ a < 25, (1 ≤ a ∧ heightB (markP4W1.compose m6MateOuter) (a - 1) = 1 ∧
        heightB (markP4W1.compose m6MateOuter) (a + 5) = 1 ∧
        ∀ j < a + 5, a ≤ j → 2 ≤ heightB (markP4W1.compose m6MateOuter) j) → a = 4 ∨ a = 12 := by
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
theorem m6_parentCuts {f : Lambda} (S : Windows.Setting 4 1 5 f m6Src m6Mate)
    (hr : S.O₂.r = 2) (h2 : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 12)
    (h1 : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 4) : S.ParentCuts := by
  obtain ⟨i2, hi2, ha2⟩ := h2
  obtain ⟨i1, hi1, ha1⟩ := h1
  have l1 : S.O₂.a 1 < S.O₂.a 2 := S.O₂.flags.a_inc 0 (by omega)
  have hA2 : S.O₂.a 2 = 12 := by
    have hc : i2 = 0 ∨ i2 = 1 := by omega
    have hd : i1 = 0 ∨ i1 = 1 := by omega
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;> simp_all
  have he : S.O₂.e 1 = 17 := by rw [S.O₂.e_eq 1 (by omega), hA2]
  refine ⟨by norm_num, by rw [m6Mate_span]; norm_num, ?_, ?_, ?_⟩
  · unfold Bal below; decide +kernel
  · unfold Bal below; decide +kernel
  · rw [hr, he, m6Mate_span]; norm_num

/-- **A `Setting` with two equal-span occurrences in the mate**, and its `ParentCuts`. -/
theorem m6_setting_two :
    ∃ S : Windows.Setting 4 1 5 (compProfile m6Mate_comp2).schur m6Src m6Mate,
      S.O₂.r = 2 ∧ S.ParentCuts := by
  obtain ⟨S, h2, hmax⟩ := m6_setting
  have h1 := hmax 4 m6Mate_comp1 m6_minor_eq
  have hr := m6_mate_occ_two S.O₂ h2 h1
  exact ⟨S, hr, m6_parentCuts S hr h2 h1⟩

end SkewRestorationClock.Strip
