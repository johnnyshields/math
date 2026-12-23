/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.BothFreeInstance

/-!
# The parts of `lem:cell-blocks` exercised at `bfSrc`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): the parts of `bf_lem_cell_blocks`, each with its premises discharged.  The head
`1` and the head `4` of `bfSrc` are free and the cell `[8, 13]` lies between them, so `eq:free-first`
holds in both reads at a free head with a cell present, and `eq:cell-blocks` holds at the cell and at
the occurrence of the source in a `Setting`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Windows SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Probes SkewRestorationClock.Grid SkewRestorationClock.Compensation Matrix
  PowerSeries

/-- `eq:free-first`, read `+`, at the free head `1`. -/
theorem bf_freeFirst_plus :
    ∀ x, rhoRow 1 (boardW (Prof.span bfSrc) (Prof.properPaddedInverse bfSrc) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span bfSrc) (Prof.properPaddedInverse bfSrc) jtSeries) 4 4
          (1 + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span bfSrc) (Prof.properPaddedInverse bfSrc) jtSeries)
          (Prof.span bfSrc - 1) (Prof.span bfSrc - 1) (1 + 1) *ᵥ x :=
  bf_lem_cell_blocks.2.2.2.1 bfSrc_hex bfSrc_free_one

/-- `eq:free-first`, read `-`, at the free head `4`. -/
theorem bf_freeFirst_minus :
    ∀ x, rhoRow 1 (boardW (Prof.span bfSrc) (Prof.properPaddedInverse bfSrc) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span bfSrc) (antiT (Prof.properPaddedInverse bfSrc)) jtSeries) 4 4
          (1 + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span bfSrc) (antiT (Prof.properPaddedInverse bfSrc)) jtSeries)
          (Prof.span bfSrc - 1) (Prof.span bfSrc - 1) (1 + 1) *ᵥ x :=
  bf_lem_cell_blocks.2.2.2.2.1 bfSrc_hex bfSrc_free_last

/-- `eq:cell-blocks` at the cell `[8, 13]` of the mate. -/
theorem bf_cellBlocksAt :
    CellBlocksAt bfSrc p4K' 4 1 p4K'_span 8 (by rw [bfSrc_span]; norm_num) :=
  bf_lem_cell_blocks.1 8 (by rw [bfSrc_span]; norm_num) bfSrc_comp

/-- The cuts of the free heads. -/
theorem bf_freeHeadCuts :
    FreeHeadCuts (Prof.properPaddedInverse bfSrc) 4 1 (4 + 1) (CoverHead bfSrc 4 1) :=
  bf_lem_cell_blocks.2.2.1

/-- The starts count. -/
theorem bf_cellBlocksCount : CellBlocksCount bfSrc bfSrc 4 1 :=
  bf_lem_cell_blocks.2.2.2.2.2

/-- **`eq:cell-blocks` at an occurrence of the source** in a `Setting`. -/
theorem bf_source_cellBlocks :
    ∃ S : Setting 4 1 (13 - 8) (compProfile bfSrc_comp).schur bfSrc bfSrc, ∃ hk : 0 < S.O₁.r,
      ∃ (hsK' : Prof.span (compProfile (S.O₁.flags.comp 0 hk)) = 4 + 1)
        (hgs : S.O₁.a (0 + 1) + (4 + 1) ≤ Prof.span bfSrc),
        CellBlocksAt bfSrc (compProfile (S.O₁.flags.comp 0 hk)) 4 1 hsK' (S.O₁.a (0 + 1)) hgs := by
  obtain ⟨S, -, -⟩ := setting_of_component_of_chart (χ := bfChart) (p := 4) (w := 1)
    bfChart_properLegal (P₁ := bfSrc) (P₂ := bfSrc) (v := 0)
    (by rw [translate_zero]; exact bfSrc_cells) bfMark_width rfl rfl bfSrc_comp (by norm_num)
  have hk := S.O₁.r_pos
  have hc := S.O₁.flags.comp 0 hk
  have hsK' : Prof.span (compProfile (S.O₁.flags.comp 0 hk)) = 4 + 1 := by
    rw [span_compProfile, S.O₁.e_eq 0 hk]; omega
  have hb := rows_lt_span bfSrc (posComp_b hc).1
  rw [S.O₁.e_eq 0 hk, bfSrc_span] at hb
  have hgs : S.O₁.a (0 + 1) + (4 + 1) ≤ Prof.span bfSrc := by rw [bfSrc_span]; omega
  exact ⟨S, hk, hsK', hgs, bf_lem_cell_blocks.2.1 (13 - 8) S (by norm_num) 0 hk hsK' hgs⟩

end SkewRestorationClock.Cell
