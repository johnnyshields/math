/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinL2Pair.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Windows.BordersWinB20Body
import SkewRestorationClock.Strip.WordsLargeSource

/-!
# A pair whose mate has a large component of two blocks: `p = 3`, `w = 2`, span `17`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`), at a component of span `l p + w` with `l = 2`.

`l2Mate`, `l2Src` are profiles with `10` rows, `p = 3`, `w = 2`, `M = 5`, span `17`: the composites
of the legal mark `pairMark` with the nonribbon outers `transpose (skewOf [2,2,2,1] [0,0,0,0])` (the
mate) and its half-turn (the source).  The proper flags:
* mate: columns `{1, 3, 4, 6, 7, 9, 12, 13, 15}`, rows `{2, 5, 6, 8, 9, 11, 12, 14, 15}`;
* source: columns `{1, 3, 4, 6, 7, 9, 10, 12, 15}`, rows `{2, 3, 5, 8, 9, 11, 12, 14, 15}`.
The mate has the component `[3, 11]` of span `8 = 2 p + w` (and two components of span `1`), the
source `[6, 14]`.  `l2_setting` is the `Windows.Setting 3 2 8` of the prime of `[3, 11]`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

def l2Mate : Profile 9 where
  r := ![2, 2, 2, 3, 4, 3, 4, 3, 4, 2]
  g := ![0, 1, 0, 2, 2, 2, 2, 2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def l2Src : Profile 9 where
  r := ![2, 3, 4, 3, 4, 3, 4, 2, 2, 2]
  g := ![0, 2, 2, 2, 2, 2, 1, 0, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The straight shape `(2, 2, 2, 1)`. -/
def l2OutD : Diagram := skewOf [2, 2, 2, 1] [0, 0, 0, 0]

/-- The outer of the mate composite. -/
def l2OuterM : Diagram := transpose l2OutD

/-- The outer of the source composite: the half-turn of the mate outer. -/
def l2OuterS : Diagram := rotate l2OuterM

theorem l2Mate_span : Prof.span l2Mate = 17 := by decide +kernel
theorem l2Src_span : Prof.span l2Src = 17 := by decide +kernel

theorem l2Mate_rows : profRows l2Mate = {2, 5, 6, 8, 9, 11, 12, 14, 15} := by decide +kernel
theorem l2Mate_cols : profCols l2Mate = {1, 3, 4, 6, 7, 9, 12, 13, 15} := by decide +kernel
theorem l2Src_rows : profRows l2Src = {2, 3, 5, 8, 9, 11, 12, 14, 15} := by decide +kernel
theorem l2Src_cols : profCols l2Src = {1, 3, 4, 6, 7, 9, 10, 12, 15} := by decide +kernel

theorem l2OuterM_connected : IsConnectedSkew l2OuterM := by decide +kernel
theorem l2OuterS_connected : IsConnectedSkew l2OuterS := isConnectedSkew_rotate l2OuterM_connected
theorem l2OuterM_span : span l2OuterM = 5 := by decide +kernel
theorem l2OuterS_span : span l2OuterS = 5 := by rw [l2OuterS, span_rotate]; exact l2OuterM_span

theorem l2OuterM_nonribbon : ¬ IsRibbon l2OuterM := notRibbon_of_exists _ (by decide +kernel)
theorem l2OuterS_nonribbon : ¬ IsRibbon l2OuterS := notRibbon_of_exists _ (by decide +kernel)

theorem l2Mate_composite : normalize l2Mate.cells = normalize (pairMark.compose l2OuterM) := by
  decide +kernel

theorem l2Src_composite : normalize l2Src.cells = normalize (pairMark.compose l2OuterS) := by
  decide +kernel

theorem l2Mate_hv : ∃ v, pairMark.compose l2OuterM = translate v l2Mate.cells :=
  exists_translate_of_normalize_eq l2Mate_composite.symm

theorem l2Src_hv : ∃ v, pairMark.compose l2OuterS = translate v l2Src.cells :=
  exists_translate_of_normalize_eq l2Src_composite.symm

theorem l2_cellSchur_outers : cellSchur l2OuterM = cellSchur l2OuterS := by
  rw [l2OuterS, cellSchur_rotate]

/-- **The skew Schur functions of the mate and of the source are equal.** -/
theorem l2Schur : l2Mate.schur = l2Src.schur := by
  have h1 : cellSchur l2Mate.cells = cellSchur (pairMark.compose l2OuterM) := by
    rw [← cellSchur_normalize l2Mate.cells, l2Mate_composite, cellSchur_normalize]
  have h2 : cellSchur l2Src.cells = cellSchur (pairMark.compose l2OuterS) := by
    rw [← cellSchur_normalize l2Src.cells, l2Src_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq pairMark_legal l2OuterM_connected l2OuterS_connected
    l2_cellSchur_outers
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

/-- The source is not the half-turn of the mate. -/
theorem l2_not_halfturn :
    profCols l2Src ≠ (profRows l2Mate).image (fun x => 17 - x) := by
  rw [l2Src_cols, l2Mate_rows]; decide +kernel

theorem l2Mate_comp : IsPosComp (profRows l2Mate, profCols l2Mate) 3 11 := by
  rw [l2Mate_rows, l2Mate_cols, isPosComp_iff_bdd]; decide +kernel

theorem l2Src_comp : IsPosComp (profRows l2Src, profCols l2Src) 6 14 := by
  rw [l2Src_rows, l2Src_cols, isPosComp_iff_bdd]; decide +kernel

theorem l2_xi_zero : l2Src.xi 0 = l2Mate.xi 0 := by decide +kernel

theorem l2_largeHeights_src : LargeHeights (pairMark.compose l2OuterS) 3 2 17 :=
  largeHeights_of_key (by decide +kernel)

/-- Every occurrence of span `8` in the source satisfies the divisibility of a `Setting` for
`p = 3`, `w = 2`. -/
theorem l2Src_hsrc (O : ProfileOcc l2Src (compProfile l2Mate_comp).schur (11 - 3)) :
    ∀ j, j ≤ O.r → ((3 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 2) :=
  hsrc_of_largeHeights (w := 2) (M := 5) (A := l2OuterS) pairMark_legal pairMark_period
    pairMark_width (by norm_num) l2OuterS_connected l2OuterS_span l2Src_hv
    (by rw [l2Src_span]; exact l2_largeHeights_src) (by norm_num) (by norm_num) O

/-- **The `Setting` of the pair**: `p = 3`, `w = 2`, span `8 = 2 p + w`, prime the Schur function of
the mate component `[3, 11]`. -/
theorem l2_setting :
    ∃ S : Setting 3 2 (11 - 3) (compProfile l2Mate_comp).schur l2Src l2Mate,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 3) ∧
      ∀ A', IsPosComp (profRows l2Mate, profCols l2Mate) A' (A' + (11 - 3)) →
        bd toep (window (profRows l2Mate) A' (A' + (11 - 3) + 1))
          (window (profCols l2Mate) A' (A' + (11 - 3) + 1)) = (compProfile l2Mate_comp).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) l2Schur.symm
    (properDet_eq_of_schur_eq l2Schur.symm l2_xi_zero) l2Mate_comp (by norm_num) (by norm_num)
    l2Src_hsrc

end SkewRestorationClock.Windows
