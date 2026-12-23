/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.Combinatorics.Young.SkewSchurPolynomial
import EdreiRecon.Schur

/-!
# Skew Schur polynomials and the supersymmetric hook criterion

The content of this module now lives in `Shields.Combinatorics.Young.SkewSchurPolynomial`,
shared across the papers in this repository and written in the form a Mathlib pull request
would take.  Nothing was dropped in the move and no statement changed; what remains here is
the re-export, so that every reference in this development resolves exactly as before.

The shape side of `shields-2026-zero-reconstruction-edrei.tex`, Appendix A
(`app:spectral-tests`): the skew Schur specializations of `lem:app-skew-Schur`, and the
supersymmetric tableau criterion that step (i) of `prop:app-no-finite` invokes at the
integral point `a = M`.  `EdreiRecon.SchurBridge` states the criterion in the form
`prop:app-no-finite` uses.

`superSkewSchur_bot_pos_iff` is the straight-shape form `λ_{b+1} ≤ a`, the `(b, a)` hook
containment step (i) needs.  Skew Jacobi--Trudi is not proved there and is not assumed
here: `adm_iff_blockCondition_of_superSkewSchur` and `adm_iff_rowLen_of_superSkewSchur_pos`
carry it as an explicit hypothesis `hJT` in their own types.
-/

namespace EdreiRecon

export Shields (skewCells mem_skewCells skewCells_bot skewCells_eq_empty_iff notMem_of_row_le
  notMem_of_col_le skewColLen skewRowLen skewColLen_transpose exists_skewColLen_pos SkewSSYT
  SkewSSYT.row_weak SkewSSYT.col_strict SkewSSYT.zeros SkewSSYT.ext SkewSSYT.entry_add_sub_le
  SkewSSYT.sub_colLen_le_entry BoundedSkewSSYT BoundedSkewSSYT.ext
  BoundedSkewSSYT.lt_of_mem_cells BoundedSkewSSYT.zeros BoundedSkewSSYT.restrict_injective
  BoundedSkewSSYT.skewColLen_le BoundedSkewSSYT.skewHighestWeight BoundedSkewSSYT.ofEmpty
  BoundedSkewSSYT.eq_of_skewCells_eq_empty skewSchur boundedSkewSSYTBotEquiv skewSchur_bot
  skewSchur_nonneg skewSchur_eq_zero_of_lt_skewColLen skewSchur_pos skewSchur_pos_iff
  skewSchur_transpose_pos_iff skewSchur_of_le finite_between youngIcc
  mem_youngIcc dropCols mem_dropCols dropCols_le superSkewSchur superSkewSchur_zero_odd
  superSkewSchur_zero_even superSkewSchur_bot_zero_odd NoBigRect noBigRect_iff_rowLen
  superSkewSchur_eq_zero_of_block le_sup_dropCols skewColLen_sup_dropCols_le
  skewRowLen_sup_dropCols_le superSkewSchur_pos superSkewSchur_pos_iff
  superSkewSchur_pos_iff_rowLen rowLen_bot superSkewSchur_bot_pos_iff
  adm_iff_rowLen_of_superSkewSchur_pos belowCount belowCount_zero belowCount_mono
  belowCount_le_card belowCount_window belowCount_eq_self belowCount_eq_card tailSet mem_tailSet
  tailSet_compl belowCount_tailSet IndexHook AllWindows BlockCondition
  allWindows_iff_blockCondition indexHook_iff_window_tail indexHook_iff_blockCondition
  belowCount_add_le betaMem_lower betaDiagram mem_betaDiagram tailSet_subset_range card_tailSet
  betaDiagram_tailSet_le noBigRect_betaDiagram superSkewSchur_betaDiagram_pos_iff
  adm_iff_blockCondition_of_superSkewSchur not_noBigRect_rect_two
  superSkewSchur_rect_two_eq_zero superSkewSchur_rect_one_two_pos mem_betaDiagram_example
  notMem_betaDiagram_example mem_betaDiagram_example_row_two notMem_betaDiagram_example_row_two
  tailSet_example blockCondition_example not_blockCondition_example)

end EdreiRecon
