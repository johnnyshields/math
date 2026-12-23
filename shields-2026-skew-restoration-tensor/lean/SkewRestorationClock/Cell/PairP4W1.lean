/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PairP4W1.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cell.Pair20Schur

/-!
# A source and a mate with `p = 4`, `w = 1`, span `17`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): a Schur-equal pair for the private-return calibration, with `w + 2 ≤ p`.

`p4Src`, `p4Mate` are profiles with `12` rows and span `17`, the composites of one legal mark `p4Mark`
(period `4`, width `1`, case (b), inner a ribbon of `5` cells) with the outers `p4OutS` and `p4OutM`,
which are half-turns of each other, up to translation.  The proper flags:
* source: rows `{1, 2, 4, 5, 6, 9, 10, 12, 13, 14, 16}`, columns `{1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16}`;
* mate: rows `{1, 2, 5, 6, 8, 9, 10, 12, 13, 14, 16}`, columns `{1, 2, 4, 5, 6, 8, 10, 12, 13, 14, 16}`.
The source has the single positive component `[8, 13]` of span `5`, the mate `[4, 9]`; their window
minors are the same minor.  The mate is not the half-turn of the source.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon

def p4Src : Profile 11 where
  r := ![1, 2, 2, 3, 3, 2, 3, 1, 1, 2, 1, 1]
  g := ![0, 0, 1, 2, 1, 1, 0, 0, 0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def p4Mate : Profile 11 where
  r := ![1, 2, 1, 1, 2, 2, 3, 3, 2, 3, 1, 1]
  g := ![0, 0, 0, 0, 0, 1, 2, 1, 1, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The inner of the mark: a ribbon of `5` cells. -/
def p4Inner : Profile 3 where
  r := ![1, 2, 1, 1]
  g := ![0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The outer profile of the source composite, the straight shape `(2,2,1)`. -/
def p4OutS : Profile 2 where
  r := ![2, 2, 1]
  g := ![1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The outer profile of the mate composite, `(2,2,2)/(1)`. -/
def p4OutM : Profile 2 where
  r := ![1, 2, 2]
  g := ![0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem p4Src_span : Prof.span p4Src = 17 := by decide +kernel
theorem p4Mate_span : Prof.span p4Mate = 17 := by decide +kernel
theorem p4Src_rows : profRows p4Src = {1, 2, 4, 5, 6, 9, 10, 12, 13, 14, 16} := by decide +kernel
theorem p4Src_cols : profCols p4Src = {1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16} := by decide +kernel
theorem p4Mate_rows : profRows p4Mate = {1, 2, 5, 6, 8, 9, 10, 12, 13, 14, 16} := by decide +kernel
theorem p4Mate_cols : profCols p4Mate = {1, 2, 4, 5, 6, 8, 10, 12, 13, 14, 16} := by decide +kernel

/-- The legal mark of the pair: inner `p4Inner`, one marked cell, period `4`, case (b). -/
def p4Mark : MarkedInner := ⟨p4Inner.cells, {(3, 3)}, (-3, 1), .b⟩

theorem p4Mark_legal : p4Mark.IsLegal := by decide +kernel
theorem p4Mark_period : p4Mark.period = ((4 : ℕ) : ℤ) := by decide +kernel
theorem p4Mark_width : p4Mark.width = 1 := by decide +kernel

/-- The outer of the source composite: the half-turn of the transpose of `p4OutS`'s cells. -/
def p4OuterS : Diagram := rotate (transpose p4OutS.cells)

/-- The outer of the mate composite. -/
def p4OuterM : Diagram := rotate (transpose p4OutM.cells)

theorem p4OuterS_connected : IsConnectedSkew p4OuterS := by decide +kernel
theorem p4OuterM_connected : IsConnectedSkew p4OuterM := by decide +kernel

theorem p4Src_composite : normalize p4Src.cells = normalize (p4Mark.compose p4OuterS) := by
  decide +kernel

theorem p4Mate_composite : normalize p4Mate.cells = normalize (p4Mark.compose p4OuterM) := by
  decide +kernel

/-- The outers are half-turns of each other, up to translation: their Schur functions agree. -/
theorem p4OuterM_eq_rotate : normalize (rotate p4OuterS) = normalize p4OuterM := by
  decide +kernel

theorem p4_cellSchur_outers : cellSchur p4OuterS = cellSchur p4OuterM := by
  rw [← cellSchur_normalize p4OuterM, ← p4OuterM_eq_rotate, cellSchur_normalize, cellSchur_rotate]

/-- **The skew Schur functions of the source and the mate are equal.** -/
theorem p4Schur : p4Src.schur = p4Mate.schur := by
  have h1 : cellSchur p4Src.cells = cellSchur (p4Mark.compose p4OuterS) := by
    rw [← cellSchur_normalize p4Src.cells, p4Src_composite, cellSchur_normalize]
  have h2 : cellSchur p4Mate.cells = cellSchur (p4Mark.compose p4OuterM) := by
    rw [← cellSchur_normalize p4Mate.cells, p4Mate_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq p4Mark_legal p4OuterS_connected p4OuterM_connected
    p4_cellSchur_outers
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

/-- The mark translated so that its composites are the cell diagrams of the profiles. -/
def p4Mark' : MarkedInner := p4Mark.translate (6, 6)

theorem p4Mark'_legal : p4Mark'.IsLegal := MarkedInner.isLegal_translate _ p4Mark_legal

theorem p4Mark'_period : p4Mark'.period = ((4 : ℕ) : ℤ) := by
  rw [p4Mark', MarkedInner.period_translate]; exact p4Mark_period

theorem p4Mark'_width : p4Mark'.width = 1 := by
  rw [p4Mark', MarkedInner.width_translate]; exact p4Mark_width

theorem p4Src_cells : p4Src.cells = p4Mark'.compose p4OuterS := by
  rw [p4Mark', MarkedInner.compose_translate]; decide +kernel

theorem p4Mate_cells : p4Mate.cells = p4Mark'.compose p4OuterM := by
  rw [p4Mark', MarkedInner.compose_translate]; decide +kernel

/-- The proper flags of the source. -/
def p4SrcFlags : Finset ℕ × Finset ℕ :=
  ({1, 2, 4, 5, 6, 9, 10, 12, 13, 14, 16}, {1, 2, 4, 5, 6, 8, 9, 10, 12, 14, 16})

/-- The proper flags of the mate. -/
def p4MateFlags : Finset ℕ × Finset ℕ :=
  ({1, 2, 5, 6, 8, 9, 10, 12, 13, 14, 16}, {1, 2, 4, 5, 6, 8, 10, 12, 13, 14, 16})

theorem p4Src_flags : (profRows p4Src, profCols p4Src) = p4SrcFlags := by
  rw [p4Src_rows, p4Src_cols]; rfl

theorem p4Mate_flags : (profRows p4Mate, profCols p4Mate) = p4MateFlags := by
  rw [p4Mate_rows, p4Mate_cols]; rfl

theorem p4SrcFlags_hAt_zero (k : ℕ) (hk : 17 ≤ k) : hAt p4SrcFlags k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [hAt_succ, ih, step]
    have h1 : k ∉ p4SrcFlags.1 := by
      simp only [p4SrcFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : k ∉ p4SrcFlags.2 := by
      simp only [p4SrcFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    simp [h1, h2]

theorem p4MateFlags_hAt_zero (k : ℕ) (hk : 17 ≤ k) : hAt p4MateFlags k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [hAt_succ, ih, step]
    have h1 : k ∉ p4MateFlags.1 := by
      simp only [p4MateFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : k ∉ p4MateFlags.2 := by
      simp only [p4MateFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    simp [h1, h2]

theorem p4Src_comp : IsPosComp (profRows p4Src, profCols p4Src) 8 13 := by
  rw [p4Src_flags, isPosComp_iff_bdd]; decide +kernel

theorem p4Mate_comp : IsPosComp (profRows p4Mate, profCols p4Mate) 4 9 := by
  rw [p4Mate_flags, isPosComp_iff_bdd]; decide +kernel

/-- **The only positive component of span `5` of the source is `[8, 13]`.** -/
theorem p4Src_span5 (a : ℕ) (h : IsPosComp (profRows p4Src, profCols p4Src) a (a + 5)) : a = 8 := by
  rw [p4Src_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 18, (a < a + 5 ∧ hAt p4SrcFlags a = 0 ∧
      (∀ j < a + 5, a ≤ j → 0 < hAt p4SrcFlags (j + 1)) ∧ hAt p4SrcFlags (a + 5 + 1) = 0) →
      a = 8 := by decide +kernel
  have hlt : a < 18 := by
    by_contra hge
    push Not at hge
    have := h.2.2.1 a (by omega) (le_refl a)
    rw [p4SrcFlags_hAt_zero (a + 1) (by omega)] at this
    exact lt_irrefl _ this
  exact key a hlt h

/-- **The only positive component of span `5` of the mate is `[4, 9]`.** -/
theorem p4Mate_span5 (a : ℕ) (h : IsPosComp (profRows p4Mate, profCols p4Mate) a (a + 5)) :
    a = 4 := by
  rw [p4Mate_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 18, (a < a + 5 ∧ hAt p4MateFlags a = 0 ∧
      (∀ j < a + 5, a ≤ j → 0 < hAt p4MateFlags (j + 1)) ∧ hAt p4MateFlags (a + 5 + 1) = 0) →
      a = 4 := by decide +kernel
  have hlt : a < 18 := by
    by_contra hge
    push Not at hge
    have := h.2.2.1 a (by omega) (le_refl a)
    rw [p4MateFlags_hAt_zero (a + 1) (by omega)] at this
    exact lt_irrefl _ this
  exact key a hlt h

theorem p4Src_win_rows : window (profRows p4Src) 8 (8 + 5 + 1) = {9, 10, 12, 13} := by
  rw [p4Src_rows]; decide +kernel

theorem p4Src_win_cols : window (profCols p4Src) 8 (8 + 5 + 1) = {8, 9, 10, 12} := by
  rw [p4Src_cols]; decide +kernel

theorem p4Mate_win_rows : window (profRows p4Mate) 4 (4 + 5 + 1) = {5, 6, 8, 9} := by
  rw [p4Mate_rows]; decide +kernel

theorem p4Mate_win_cols : window (profCols p4Mate) 4 (4 + 5 + 1) = {4, 5, 6, 8} := by
  rw [p4Mate_cols]; decide +kernel

/-- The window minor of the component of the source is the minor of the inner. -/
theorem p4_minor_src : bd toep (window (profRows p4Src) 8 (8 + 5 + 1))
    (window (profCols p4Src) 8 (8 + 5 + 1)) = bd toep ({1, 2, 4, 5} : Finset ℕ) {0, 1, 2, 4} := by
  rw [p4Src_win_rows, p4Src_win_cols]
  have := Grid.bd_toep_shift ({1, 2, 4, 5} : Finset ℕ) {0, 1, 2, 4} (by decide) 8
  rw [← this]; congr 1

theorem p4_minor_mate : bd toep (window (profRows p4Mate) 4 (4 + 5 + 1))
    (window (profCols p4Mate) 4 (4 + 5 + 1)) = bd toep ({1, 2, 4, 5} : Finset ℕ) {0, 1, 2, 4} := by
  rw [p4Mate_win_rows, p4Mate_win_cols]
  have := Grid.bd_toep_shift ({1, 2, 4, 5} : Finset ℕ) {0, 1, 2, 4} (by decide) 4
  rw [← this]; congr 1

/-- The prime of the pair: the Schur function of the component `[4, 9]` of the mate. -/
noncomputable def p4F : Lambda := (compProfile p4Mate_comp).schur

theorem p4F_eq_minor : p4F = bd toep ({1, 2, 4, 5} : Finset ℕ) {0, 1, 2, 4} := by
  rw [p4F, compProfile_schur, show (9 : ℕ) + 1 = 4 + 5 + 1 from rfl]
  exact p4_minor_mate

theorem p4Src_f : (compProfile p4Src_comp).schur = p4F := by
  rw [p4F_eq_minor, compProfile_schur, show (13 : ℕ) + 1 = 8 + 5 + 1 from rfl]
  exact p4_minor_src

theorem p4Src_profileOcc : ∃ O : ProfileOcc p4Src p4F 5, ∃ i, i < O.r ∧ O.a (i + 1) = 8 := by
  obtain ⟨O, h1, -⟩ := Grid.profileOcc_of_flags p4Src p4Src_comp
  rw [← p4Src_f]
  exact ⟨O, h1⟩

theorem p4Mate_profileOcc : ∃ O : ProfileOcc p4Mate p4F 5, ∃ i, i < O.r ∧ O.a (i + 1) = 4 := by
  obtain ⟨O, h1, -⟩ := Grid.profileOcc_of_flags p4Mate p4Mate_comp
  exact ⟨O, h1⟩

theorem p4_xi_zero : p4Src.xi 0 = p4Mate.xi 0 := by decide +kernel

/-- Every occurrence of span `5` in the source satisfies the divisibility of a `Setting` for
`p = 4`, `w = 1`. -/
theorem p4Src_hsrc (O : ProfileOcc p4Src (compProfile p4Mate_comp).schur 5) :
    ∀ j, j ≤ O.r → ((4 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 1) := by
  have hs : ∀ k, 1 ≤ k → k ≤ O.r → O.a k = 8 := by
    intro k hk1 hk2
    obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hc := O.flags.comp i (by omega)
    rw [O.e_eq i (by omega)] at hc
    exact p4Src_span5 _ hc
  intro j hj
  change (4 : ℤ) ∣ _
  have hN : O.e O.r = 17 := by rw [O.flags.e_last]; exact p4Src_span
  rcases Nat.eq_zero_or_pos j with h0 | hj0
  · subst h0
    have e0 : O.e 0 = O.a 1 + 5 := O.e_eq 0 O.r_pos
    have a0 : O.a 0 = 0 := O.flags.a_zero
    have h1 := hs 1 le_rfl O.r_pos
    omega
  · rcases hj.lt_or_eq with hlt | heq
    · have e1 : O.e j = O.a (j + 1) + 5 := O.e_eq j hlt
      have h1 := hs j hj0 hj
      have h2 := hs (j + 1) (by omega) hlt
      omega
    · subst heq
      have h1 := hs O.r hj0 le_rfl
      omega

/-- **The `Setting` of the pair**: `p = 4`, `w = 1`, span `5`, prime the Schur function of the
component `[4, 9]` of the mate. -/
theorem p4_setting :
    ∃ S : Windows.Setting 4 1 (9 - 4) (compProfile p4Mate_comp).schur p4Src p4Mate,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 4) ∧
      ∀ A', IsPosComp (profRows p4Mate, profCols p4Mate) A' (A' + (9 - 4)) →
        bd toep (window (profRows p4Mate) A' (A' + (9 - 4) + 1))
          (window (profCols p4Mate) A' (A' + (9 - 4) + 1)) = (compProfile p4Mate_comp).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) p4Schur (properDet_eq_of_schur_eq p4Schur p4_xi_zero)
    p4Mate_comp (by norm_num) (by norm_num) p4Src_hsrc

end SkewRestorationClock.Cell
