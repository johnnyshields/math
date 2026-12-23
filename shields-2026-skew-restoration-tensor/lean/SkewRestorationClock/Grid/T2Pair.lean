/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/T2Pair.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Windows.BordersWinL2Windows

/-!
# A pair with `t = 2` and a neutral free site `(1, 1)`: `p = 3`, `w = 2`, span `17`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»: the neutral
choices at the free sites of the trial are arbitrary.

The pair of `Windows/BordersWinL2Pair` has the free coarse sites `0`, `4`, `5` with the neutral bits
`(Y, X) = (0, 0)` at the interior site `4`.  Here the outer `t2OuterM` has the bits `(1, 1)` at the site
`4` (the closed coarse word has the same heights), `t2Mate = pairMark ∘ t2OuterM` and the source is the
composite with the half-turn of the outer.  The mate has the single large component `[3, 11]` of span
`2 p + w`, the source `[6, 14]`; `t2_setting` is the `Windows.Setting 3 2 8` of its prime.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

/-- The coarse bits of the outer: columns. -/
def t2Y (k : ℕ) : ℤ := if k = 0 ∨ k = 1 ∨ k = 4 then 1 else 0

/-- The coarse bits of the outer: rows. -/
def t2X (k : ℕ) : ℤ := if k = 3 ∨ k = 4 ∨ k = 5 then 1 else 0

def t2OuterM : Diagram := fromBits 5 t2Y t2X

def t2OuterS : Diagram := rotate t2OuterM

def t2Mate : Profile 8 where
  r := ![2, 3, 5, 4, 3, 4, 3, 4, 2]
  g := ![0, 2, 2, 2, 2, 2, 2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

def t2Src : Profile 8 where
  r := ![2, 3, 4, 3, 4, 3, 5, 4, 2]
  g := ![0, 2, 2, 2, 2, 2, 2, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem t2Mate_span : Prof.span t2Mate = 17 := by decide +kernel
theorem t2Src_span : Prof.span t2Src = 17 := by decide +kernel

theorem t2Mate_rows : profRows t2Mate = {2, 5, 6, 8, 9, 11, 14, 15} := by decide +kernel
theorem t2Mate_cols : profCols t2Mate = {1, 3, 4, 6, 7, 9, 12, 15} := by decide +kernel
theorem t2Src_rows : profRows t2Src = {2, 5, 8, 9, 11, 12, 14, 15} := by decide +kernel
theorem t2Src_cols : profCols t2Src = {1, 3, 6, 7, 9, 10, 12, 15} := by decide +kernel

theorem t2OuterM_connected : IsConnectedSkew t2OuterM := by decide +kernel
theorem t2OuterS_connected : IsConnectedSkew t2OuterS := isConnectedSkew_rotate t2OuterM_connected
theorem t2OuterM_span : span t2OuterM = 5 := by decide +kernel
theorem t2OuterS_span : span t2OuterS = 5 := by rw [t2OuterS, span_rotate]; exact t2OuterM_span

theorem t2Mate_composite : normalize t2Mate.cells = normalize (pairMark.compose t2OuterM) := by
  decide +kernel

theorem t2Src_composite : normalize t2Src.cells = normalize (pairMark.compose t2OuterS) := by
  decide +kernel

theorem t2Mate_hv : ∃ v, pairMark.compose t2OuterM = translate v t2Mate.cells :=
  exists_translate_of_normalize_eq t2Mate_composite.symm

theorem t2Src_hv : ∃ v, pairMark.compose t2OuterS = translate v t2Src.cells :=
  exists_translate_of_normalize_eq t2Src_composite.symm

theorem t2_cellSchur_outers : cellSchur t2OuterM = cellSchur t2OuterS := by
  rw [t2OuterS, cellSchur_rotate]

/-- **The skew Schur functions of the mate and of the source are equal.** -/
theorem t2Schur : t2Mate.schur = t2Src.schur := by
  have h1 : cellSchur t2Mate.cells = cellSchur (pairMark.compose t2OuterM) := by
    rw [← cellSchur_normalize t2Mate.cells, t2Mate_composite, cellSchur_normalize]
  have h2 : cellSchur t2Src.cells = cellSchur (pairMark.compose t2OuterS) := by
    rw [← cellSchur_normalize t2Src.cells, t2Src_composite, cellSchur_normalize]
  have h3 := cellSchur_compose_eq pairMark_legal t2OuterM_connected t2OuterS_connected
    t2_cellSchur_outers
  have := h1.trans (h3.trans h2.symm)
  rwa [cellSchur_cells, cellSchur_cells] at this

theorem t2Mate_comp : IsPosComp (profRows t2Mate, profCols t2Mate) 3 11 := by
  rw [t2Mate_rows, t2Mate_cols, isPosComp_iff_bdd]; decide +kernel

theorem t2Src_comp : IsPosComp (profRows t2Src, profCols t2Src) 6 14 := by
  rw [t2Src_rows, t2Src_cols, isPosComp_iff_bdd]; decide +kernel

theorem t2_xi_zero : t2Src.xi 0 = t2Mate.xi 0 := by decide +kernel

theorem t2_largeHeights_src : LargeHeights (pairMark.compose t2OuterS) 3 2 17 :=
  largeHeights_of_key (by decide +kernel)

theorem t2_largeHeights_mate : LargeHeights (pairMark.compose t2OuterM) 3 2 17 :=
  largeHeights_of_key (by decide +kernel)

theorem t2Src_hsrc (O : ProfileOcc t2Src (compProfile t2Mate_comp).schur (11 - 3)) :
    ∀ j, j ≤ O.r → ((3 : ℕ) : ℤ) ∣ ((O.e j : ℤ) - O.a j - 2) :=
  hsrc_of_largeHeights (w := 2) (M := 5) (A := t2OuterS) pairMark_legal pairMark_period
    pairMark_width (by norm_num) t2OuterS_connected t2OuterS_span t2Src_hv
    (by rw [t2Src_span]; exact t2_largeHeights_src) (by norm_num) (by norm_num) O

/-- **The `Setting` of the pair**: `p = 3`, `w = 2`, span `8`, prime the Schur function of the mate
component `[3, 11]`. -/
theorem t2_setting :
    ∃ S : Setting 3 2 (11 - 3) (compProfile t2Mate_comp).schur t2Src t2Mate,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 3) ∧
      ∀ A', IsPosComp (profRows t2Mate, profCols t2Mate) A' (A' + (11 - 3)) →
        bd toep (window (profRows t2Mate) A' (A' + (11 - 3) + 1))
          (window (profCols t2Mate) A' (A' + (11 - 3) + 1)) = (compProfile t2Mate_comp).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  Grid.setting_of_component (by norm_num) t2Schur.symm
    (properDet_eq_of_schur_eq t2Schur.symm t2_xi_zero) t2Mate_comp (by norm_num) (by norm_num)
    t2Src_hsrc

end SkewRestorationClock.Windows
