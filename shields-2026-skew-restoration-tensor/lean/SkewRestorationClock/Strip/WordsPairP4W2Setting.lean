/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairP4W2Setting.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsPairP3Setting

/-!
# A `Setting` for the `p = 4`, `w = 2` pair of span `18`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

`q4Src`, `q4Mate` are profiles with `12` rows and span `18`, the composites of `markP4W2` (period
`4`, width `2`) with the outers `srcP4 = (3,3)/(1)` and `matP4 = (3,2)`, a half-turn pair.  The
source has the positive component `[8, 14]` of span `6 = p + w`, the mate `[4, 10]`.  `q4_setting`
is `Windows.Setting 4 2 6` for the prime of `[4, 10]`; its source input `hsrc` comes from
`hsrc_of_largeHeights`.  `q4_parentCuts` verifies `ParentCuts` for it.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell

def q4Src : Profile 11 where
  r := ![2, 1, 3, 3, 3, 3, 3, 2, 2, 1, 2, 2]
  g := ![0, 0, 2, 1, 2, 2, 0, 1, 0, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def q4Mate : Profile 11 where
  r := ![2, 1, 2, 2, 1, 3, 3, 3, 3, 3, 2, 2]
  g := ![0, 0, 1, 0, 0, 2, 1, 2, 2, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of the outer `srcP4`. -/
def q4OutS : Profile 1 where
  r := ![2, 3]
  g := ![1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of the outer `matP4`. -/
def q4OutM : Profile 1 where
  r := ![3, 2]
  g := ![1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem q4Src_composite :
    SkewGluing.normalize q4Src.cells = SkewGluing.normalize (markP4W2.compose srcP4) := by
  decide +kernel

theorem q4Mate_composite :
    SkewGluing.normalize q4Mate.cells = SkewGluing.normalize (markP4W2.compose matP4) := by
  decide +kernel

theorem q4OutS_normalize :
    SkewGluing.normalize q4OutS.cells = SkewGluing.normalize srcP4 := by decide +kernel
theorem q4OutM_normalize :
    SkewGluing.normalize q4OutM.cells = SkewGluing.normalize matP4 := by decide +kernel

theorem q4OutS_xi : ∀ i, q4OutS.xi i = ![4, 3] i := by decide +kernel
theorem q4OutS_zeta : ∀ i, q4OutS.zeta i = ![2, 0] i := by decide +kernel
theorem q4OutM_xi : ∀ i, q4OutM.xi i = ![4, 2] i := by decide +kernel
theorem q4OutM_zeta : ∀ i, q4OutM.zeta i = ![1, 0] i := by decide +kernel

/-- The outers have equal skew Schur functions (a `2 × 2` Jacobi--Trudi identity). -/
theorem q4_outer_schur : q4OutS.schur = q4OutM.schur := by
  unfold Profile.schur
  simp only [q4OutS_xi, q4OutS_zeta, q4OutM_xi, q4OutM_zeta]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem q4_outer_cellSchur : cellSchur srcP4 = cellSchur matP4 := by
  have h1 : cellSchur srcP4 = q4OutS.schur := by
    rw [← cellSchur_normalize srcP4, ← q4OutS_normalize, cellSchur_normalize, cellSchur_cells]
  have h2 : cellSchur matP4 = q4OutM.schur := by
    rw [← cellSchur_normalize matP4, ← q4OutM_normalize, cellSchur_normalize, cellSchur_cells]
  rw [h1, h2, q4_outer_schur]

/-- **The skew Schur functions of the source and the mate are equal.** -/
theorem q4Schur : q4Src.schur = q4Mate.schur := by
  have h1 : cellSchur q4Src.cells = cellSchur (markP4W2.compose srcP4) := by
    rw [← cellSchur_normalize q4Src.cells, q4Src_composite, cellSchur_normalize]
  have h2 : cellSchur q4Mate.cells = cellSchur (markP4W2.compose matP4) := by
    rw [← cellSchur_normalize q4Mate.cells, q4Mate_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq markP4W2_legal outers_connected.1
    outers_connected.2.1 q4_outer_cellSchur
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

theorem q4_xi_zero : q4Src.xi 0 = q4Mate.xi 0 := by decide +kernel

theorem q4Src_span : Prof.span q4Src = 18 := by decide +kernel
theorem q4Mate_span : Prof.span q4Mate = 18 := by decide +kernel

theorem q4Mate_rows : profRows q4Mate = {2, 3, 6, 7, 8, 10, 11, 12, 14, 15, 16} := by
  decide +kernel

theorem q4Mate_cols : profCols q4Mate = {1, 3, 4, 5, 7, 8, 11, 12, 13, 15, 16} := by
  decide +kernel

theorem q4Mate_comp : IsPosComp (profRows q4Mate, profCols q4Mate) 4 10 := by
  rw [q4Mate_rows, q4Mate_cols, isPosComp_iff_bdd]; decide +kernel

theorem q4Src_hv : ∃ v, markP4W2.compose srcP4 = translate v q4Src.cells :=
  exists_translate_of_normalize_eq q4Src_composite.symm

theorem q4Mate_hv : ∃ v, markP4W2.compose matP4 = translate v q4Mate.cells :=
  exists_translate_of_normalize_eq q4Mate_composite.symm

/-- Every occurrence of span `6` in the source satisfies the divisibility of a `Setting` for
`p = 4`, `w = 2` (from `LargeHeights`; no `GridBase`). -/
theorem q4Src_hsrc (O : ProfileOcc q4Src (compProfile q4Mate_comp).schur 6) :
    ∀ j, j ≤ O.r → ((4 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 2) :=
  hsrc_of_largeHeights (w := 2) (M := 4) markP4W2_legal markP4W2_period markP4W2_width
    (by norm_num) outers_connected.1 outers_span.1 q4Src_hv
    (by rw [q4Src_span]; exact p4w2_src_largeHeights) (by norm_num) (by norm_num) O

/-- **The `Setting` of the pair**: `p = 4`, `w = 2`, span `6`, prime the Schur function of the
component `[4, 10]` of the mate. -/
theorem q4_setting :
    ∃ S : Windows.Setting 4 2 6 (compProfile q4Mate_comp).schur q4Src q4Mate,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 4) ∧
      ∀ A', IsPosComp (profRows q4Mate, profCols q4Mate) A' (A' + 6) →
        bd toep (window (profRows q4Mate) A' (A' + 6 + 1))
          (window (profCols q4Mate) A' (A' + 6 + 1)) = (compProfile q4Mate_comp).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) q4Schur (properDet_eq_of_schur_eq q4Schur q4_xi_zero)
    q4Mate_comp (by norm_num) (by norm_num) q4Src_hsrc

/-- The mate has one occurrence of span `6`. -/
theorem q4_mate_occ_r {f : Lambda} (O : ProfileOcc q4Mate f 6) : O.r ≤ 1 :=
  occ_r_le_one_of_unique (B := markP4W2.compose matP4) (a₀ := 4) q4Mate_hv
    (by rw [q4Mate_span]; decide +kernel) O

/-- **`ParentCuts` of the `Setting`.** -/
theorem q4_parentCuts {f : Lambda} (S : Windows.Setting 4 2 6 f q4Src q4Mate)
    (hi : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 4) : S.ParentCuts := by
  have hr1 := q4_mate_occ_r S.O₂
  have hr : S.O₂.r = 1 := by have := S.O₂.r_pos; omega
  obtain ⟨i, hi1, hi2⟩ := hi
  have hi0 : i = 0 := by omega
  subst hi0
  have he : S.O₂.e 0 = 10 := by rw [S.O₂.e_eq 0 (by omega), hi2]
  refine ⟨by norm_num, by rw [q4Mate_span]; norm_num, ?_, ?_, ?_⟩
  · unfold Bal below; decide +kernel
  · unfold Bal below; decide +kernel
  · rw [hr, Nat.sub_self, he, q4Mate_span]; norm_num

end SkewRestorationClock.Strip
