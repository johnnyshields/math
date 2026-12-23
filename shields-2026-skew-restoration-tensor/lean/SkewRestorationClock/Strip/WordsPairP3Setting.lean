/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairP3Setting.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsLargeUnique

/-!
# A `Setting` for the `p = 3`, `w = 1` pair of span `22`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

`p3Src`, `p3Mate` are profiles with `19` rows and span `22`, the composites of `markP3W1` (period
`3`, width `1`) with the outers `srcP3 = (4,4,3,3)/(3,2,1)` and `matP3A = (4,4,4,2)/(3,2,1)`, whose
skew Schur functions agree (a `4 × 4` Jacobi--Trudi identity).  The source has the positive
component `[6, 10]` of span `4 = p + w`, the mate `[12, 16]`.  `p3_setting` is `Windows.Setting`
`3 1 4` for the prime of `[12, 16]`; its source input `hsrc` comes from `hsrc_of_largeHeights`.
`p3_parentCuts` verifies `ParentCuts` for it.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell

/-- A diagram with the same normalization is a translate. -/
theorem exists_translate_of_normalize_eq {B C : Diagram}
    (h : SkewGluing.normalize B = SkewGluing.normalize C) : ∃ v, B = translate v C := by
  refine ⟨sw B - sw C, ?_⟩
  have h1 : B = translate (sw B) (SkewGluing.normalize B) := by
    unfold SkewGluing.normalize; rw [SkewGluing.translate_translate]; simp [translate_zero]
  calc B = translate (sw B) (SkewGluing.normalize B) := h1
    _ = translate (sw B) (SkewGluing.normalize C) := by rw [h]
    _ = translate (sw B) (translate (-(sw C)) C) := rfl
    _ = translate (sw B - sw C) C := by
      rw [SkewGluing.translate_translate]; congr 1

def p3Src : Profile 18 where
  r := ![1, 1, 2, 2, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1]
  g := ![0, 0, 1, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def p3Mate : Profile 18 where
  r := ![1, 1, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 1, 1]
  g := ![0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of the outer `srcP3`. -/
def p3OutS : Profile 3 where
  r := ![1, 2, 2, 3]
  g := ![0, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The profile of the outer `matP3A`. -/
def p3OutM : Profile 3 where
  r := ![1, 2, 3, 2]
  g := ![0, 1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem p3Src_composite :
    SkewGluing.normalize p3Src.cells = SkewGluing.normalize (markP3W1.compose srcP3) := by
  decide +kernel

theorem p3Mate_composite :
    SkewGluing.normalize p3Mate.cells = SkewGluing.normalize (markP3W1.compose matP3A) := by
  decide +kernel

theorem p3OutS_normalize :
    SkewGluing.normalize p3OutS.cells = SkewGluing.normalize srcP3 := by decide +kernel
theorem p3OutM_normalize :
    SkewGluing.normalize p3OutM.cells = SkewGluing.normalize matP3A := by decide +kernel

theorem p3OutS_xi : ∀ i, p3OutS.xi i = ![7, 6, 4, 3] i := by decide +kernel
theorem p3OutS_zeta : ∀ i, p3OutS.zeta i = ![6, 4, 2, 0] i := by decide +kernel
theorem p3OutM_xi : ∀ i, p3OutM.xi i = ![7, 6, 5, 2] i := by decide +kernel
theorem p3OutM_zeta : ∀ i, p3OutM.zeta i = ![6, 4, 2, 0] i := by decide +kernel

/-- The outers have equal skew Schur functions (a `4 × 4` Jacobi--Trudi identity). -/
theorem p3_outer_schur : p3OutS.schur = p3OutM.schur := by
  unfold Profile.schur
  simp only [p3OutS_xi, p3OutS_zeta, p3OutM_xi, p3OutM_zeta]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

theorem p3_outer_cellSchur : cellSchur srcP3 = cellSchur matP3A := by
  have h1 : cellSchur srcP3 = p3OutS.schur := by
    rw [← cellSchur_normalize srcP3, ← p3OutS_normalize, cellSchur_normalize, cellSchur_cells]
  have h2 : cellSchur matP3A = p3OutM.schur := by
    rw [← cellSchur_normalize matP3A, ← p3OutM_normalize, cellSchur_normalize, cellSchur_cells]
  rw [h1, h2, p3_outer_schur]

/-- **The skew Schur functions of the source and the mate are equal.** -/
theorem p3Schur : p3Src.schur = p3Mate.schur := by
  have h1 : cellSchur p3Src.cells = cellSchur (markP3W1.compose srcP3) := by
    rw [← cellSchur_normalize p3Src.cells, p3Src_composite, cellSchur_normalize]
  have h2 : cellSchur p3Mate.cells = cellSchur (markP3W1.compose matP3A) := by
    rw [← cellSchur_normalize p3Mate.cells, p3Mate_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq markP3W1_legal outers_connected.2.2.1
    outers_connected.2.2.2.1 p3_outer_cellSchur
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

theorem p3_xi_zero : p3Src.xi 0 = p3Mate.xi 0 := by decide +kernel

theorem p3Src_span : Prof.span p3Src = 22 := by decide +kernel
theorem p3Mate_span : Prof.span p3Mate = 22 := by decide +kernel

theorem p3Mate_rows :
    profRows p3Mate = {1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 14, 15, 16, 17, 19, 20, 21} := by
  decide +kernel

theorem p3Mate_cols :
    profCols p3Mate = {1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15, 17, 18, 20, 21} := by
  decide +kernel

theorem p3Mate_comp : IsPosComp (profRows p3Mate, profCols p3Mate) 12 16 := by
  rw [p3Mate_rows, p3Mate_cols, isPosComp_iff_bdd]; decide +kernel

theorem p3Src_hv : ∃ v, markP3W1.compose srcP3 = translate v p3Src.cells :=
  exists_translate_of_normalize_eq p3Src_composite.symm

theorem p3Mate_hv : ∃ v, markP3W1.compose matP3A = translate v p3Mate.cells :=
  exists_translate_of_normalize_eq p3Mate_composite.symm

/-- Every occurrence of span `4` in the source satisfies the divisibility of a `Setting` for
`p = 3`, `w = 1` (from `LargeHeights`; no `GridBase`). -/
theorem p3Src_hsrc (O : ProfileOcc p3Src (compProfile p3Mate_comp).schur 4) :
    ∀ j, j ≤ O.r → ((3 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 1) :=
  hsrc_of_largeHeights (w := 1) (M := 7) markP3W1_legal markP3W1_period markP3W1_width
    (by norm_num) outers_connected.2.2.1 outers_span.2.2.1 p3Src_hv
    (by rw [p3Src_span]; exact p3w1_src_largeHeights) (by norm_num) (by norm_num) O

/-- **The `Setting` of the pair**: `p = 3`, `w = 1`, span `4`, prime the Schur function of the
component `[12, 16]` of the mate. -/
theorem p3_setting :
    ∃ S : Windows.Setting 3 1 4 (compProfile p3Mate_comp).schur p3Src p3Mate,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 12) ∧
      ∀ A', IsPosComp (profRows p3Mate, profCols p3Mate) A' (A' + 4) →
        bd toep (window (profRows p3Mate) A' (A' + 4 + 1))
          (window (profCols p3Mate) A' (A' + 4 + 1)) = (compProfile p3Mate_comp).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) p3Schur (properDet_eq_of_schur_eq p3Schur p3_xi_zero)
    p3Mate_comp (by norm_num) (by norm_num) p3Src_hsrc

/-- The mate occurrence of the `Setting` is the single component `[12, 16]`. -/
theorem p3_mate_occ_r {f : Lambda} (O : ProfileOcc p3Mate f 4) : O.r ≤ 1 :=
  occ_r_le_one_of_unique (B := markP3W1.compose matP3A) (a₀ := 12) p3Mate_hv
    (by rw [p3Mate_span]; decide +kernel) O

/-- **`ParentCuts` of the `Setting`.** -/
theorem p3_parentCuts {f : Lambda} (S : Windows.Setting 3 1 4 f p3Src p3Mate)
    (hi : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 12) : S.ParentCuts := by
  have hr1 := p3_mate_occ_r S.O₂
  have hr : S.O₂.r = 1 := by have := S.O₂.r_pos; omega
  obtain ⟨i, hi1, hi2⟩ := hi
  have hi0 : i = 0 := by omega
  subst hi0
  have he : S.O₂.e 0 = 16 := by rw [S.O₂.e_eq 0 (by omega), hi2]
  refine ⟨by norm_num, by rw [p3Mate_span]; norm_num, ?_, ?_, ?_⟩
  · unfold Bal below; decide +kernel
  · unfold Bal below; decide +kernel
  · rw [hr, Nat.sub_self, he, p3Mate_span]; norm_num

end SkewRestorationClock.Strip
