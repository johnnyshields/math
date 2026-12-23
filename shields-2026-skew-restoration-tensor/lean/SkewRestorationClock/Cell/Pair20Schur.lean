/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20Schur.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cell.Pair20
import SkewRestorationClock.Strip.WordsGridWitness

/-!
# The equality of the Schur functions of the `N = 20` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): the interior shape of the matched source border.

The transposes of the cell diagrams of `pairSrc` and `pairMate` are the composites `ω ∘ B` and
`ω ∘ B'` of the chart-figure mark `ω` (`p = 3`, `w = 2`) with the outers `B = (3,3,2,1)/(1)` and
`B' = (3,3,3,2)/(2,1)` (the transposes of `(4,3,2)/(1)` and `(4,4,3)/(2,1)`, a half-turn
pair).
`cellSchur_compose_eq` turns the equality `s_B = s_{B'}` (a `4 × 4` Jacobi--Trudi identity) into
`PairSchur`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip

/-- The outer `(3,3,2,1)/(1)`. -/
def pairOuter : Profile 3 where
  r := ![2, 3, 2, 1]
  g := ![1, 1, 0]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

/-- The outer `(3,3,3,2)/(2,1)`. -/
def pairOuter' : Profile 3 where
  r := ![1, 2, 3, 2]
  g := ![0, 1, 1]
  r_pos := by decide
  g_lt_castSucc := by decide
  g_lt_succ := by decide

theorem pairOuter_xi : ∀ i, pairOuter.xi i = ![6, 5, 3, 1] i := by decide +kernel
theorem pairOuter_zeta : ∀ i, pairOuter.zeta i = ![4, 2, 1, 0] i := by decide +kernel
theorem pairOuter'_xi : ∀ i, pairOuter'.xi i = ![6, 5, 4, 2] i := by decide +kernel
theorem pairOuter'_zeta : ∀ i, pairOuter'.zeta i = ![5, 3, 1, 0] i := by decide +kernel

theorem pairOuter_schur : pairOuter.schur = pairOuter'.schur := by
  unfold Profile.schur
  simp only [pairOuter_xi, pairOuter_zeta, pairOuter'_xi, pairOuter'_zeta]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The transposed cell diagram of the source is a translate-normalized composite. -/
theorem pairSrc_composite :
    normalize (transpose pairSrc.cells) = normalize (chartFigureInner.compose pairOuter.cells) := by
  decide +kernel

theorem pairMate_composite :
    normalize (transpose pairMate.cells) =
      normalize (chartFigureInner.compose pairOuter'.cells) := by
  decide +kernel

theorem cellSchur_normalize (D : Diagram) : cellSchur (normalize D) = cellSchur D :=
  cellSchur_translate _ D

/-- **The skew Schur functions of the source and the mate are equal.** -/
theorem pairSchur : PairSchur := by
  have h1 : cellSchur (transpose pairSrc.cells) =
      cellSchur (chartFigureInner.compose pairOuter.cells) := by
    rw [← cellSchur_normalize (transpose pairSrc.cells), pairSrc_composite, cellSchur_normalize]
  have h2 : cellSchur (transpose pairMate.cells) =
      cellSchur (chartFigureInner.compose pairOuter'.cells) := by
    rw [← cellSchur_normalize (transpose pairMate.cells), pairMate_composite, cellSchur_normalize]
  have h3 : cellSchur (chartFigureInner.compose pairOuter.cells) =
      cellSchur (chartFigureInner.compose pairOuter'.cells) :=
    cellSchur_compose_eq witness_legal (Profile.isConnectedSkew_cells _)
      (Profile.isConnectedSkew_cells _)
      (by rw [cellSchur_cells, cellSchur_cells]; exact pairOuter_schur)
  have h4 : cellSchur (transpose pairSrc.cells) = cellSchur (transpose pairMate.cells) := by
    rw [h1, h2, h3]
  rw [cellSchur_transpose, cellSchur_transpose] at h4
  have h5 := congrArg schurInvolution h4
  rw [schurInvolution_involutive _, schurInvolution_involutive _, cellSchur_cells, cellSchur_cells]
    at h5
  exact h5

/-- **The `Setting` of the pair**: `p = 3`, `w = 2`, span `5`, prime the Schur function of the
component `[6, 11]` of the mate. -/
theorem pair_setting_unconditional :
    ∃ S : Windows.Setting 3 2 (11 - 6) (compProfile pairMate_comp1).schur pairSrc pairMate,
      (∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 6) ∧
      ∀ A', IsPosComp (profRows pairMate, profCols pairMate) A' (A' + (11 - 6)) →
        bd toep (window (profRows pairMate) A' (A' + (11 - 6) + 1))
          (window (profCols pairMate) A' (A' + (11 - 6) + 1)) = (compProfile pairMate_comp1).schur →
        ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A' :=
  pair_setting pairSchur

end SkewRestorationClock.Cell
