/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.BothFreeCell
import SkewRestorationClock.Cell.LemCellBlocksPaperFinal

/-!
# `lem_cell_blocks_paper_final` at a source with both end heads free

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): `lem_cell_blocks_paper_final` applied to `bfSrc` as its own Schur mate (`p = 4`,
`w = 1`, `M' = 4`, the cell `[8, 13]` covering the heads `2` and `3`), with `K = p4K'`.  Every
hypothesis is a theorem of `BothFreeSource` and `BothFreeCell`.  The consequences exercise the parts:

* `bf_freeFirst_plus`, `bf_freeFirst_minus`: `eq:free-first` in both reads on the free heads `1` and `4`;
* `bf_cellBlocksAt`: `eq:cell-blocks` at the cell `[8, 13]` of the mate;
* `bf_source_cellBlocks`: `eq:cell-blocks` at the occurrence of the source in a `Setting`;
* `bf_freeHeadCuts`, `bf_cellBlocksCount`: the cuts of the free heads and the starts count.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Windows SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Strip SkewRestorationClock.Ribbon SkewRestorationClock.Domino
  SkewRestorationClock.Probes SkewRestorationClock.Grid SkewRestorationClock.Compensation Matrix
  PowerSeries

theorem bfSrc_largeComp {a l : ℕ} (h : LargeComp bfSrc 4 1 a l) : a = 2 ∧ l = 1 := by
  obtain ⟨A, B, hc, hl, hA, hB⟩ := h
  obtain ⟨rfl, rfl⟩ := bfSrc_classify hc hl
  omega

theorem bfSrc_hex : ∃ a l, LargeComp bfSrc 4 1 a l :=
  ⟨2, 1, 8, 13, bfSrc_comp, by norm_num, rfl, by norm_num⟩

theorem bfSrc_free_one : ¬ CoverHead bfSrc 4 1 1 := by
  rintro ⟨a, l, hl, h1, h2⟩
  have := bfSrc_largeComp hl
  omega

theorem bfSrc_free_last : ¬ CoverHead bfSrc 4 1 4 := by
  rintro ⟨a, l, hl, h1, h2⟩
  have := bfSrc_largeComp hl
  omega

theorem bfSrc_span_D : span bfChart.D = 4 + 1 := bfOuter_data.2.2.2.1

/-- **`lem_cell_blocks_paper_final` at `bfSrc`**, `K = p4K'`. -/
theorem bf_lem_cell_blocks :
    (∀ g₂ (hgs : g₂ + (4 + 1) ≤ Prof.span bfSrc),
        IsPosComp (profRows bfSrc, profCols bfSrc) g₂ (g₂ + (4 + 1)) →
          CellBlocksAt bfSrc p4K' 4 1 p4K'_span g₂ hgs) ∧
    (∀ (s : ℕ) (St : Setting 4 1 s (compProfile bfSrc_comp).schur bfSrc bfSrc), s = 4 + 1 → ∀ (k : ℕ) (hk : k < St.O₁.r)
        (hsK' : Prof.span (compProfile (St.O₁.flags.comp k hk)) = 4 + 1)
        (hgs : St.O₁.a (k + 1) + (4 + 1) ≤ Prof.span bfSrc),
        CellBlocksAt bfSrc (compProfile (St.O₁.flags.comp k hk)) 4 1 hsK' (St.O₁.a (k + 1)) hgs) ∧
    FreeHeadCuts (Prof.properPaddedInverse bfSrc) 4 1 (4 + 1) (CoverHead bfSrc 4 1) ∧
    ((∃ a l, LargeComp bfSrc 4 1 a l) → ¬ CoverHead bfSrc 4 1 1 →
      ∀ x, rhoRow 1 (boardW (Prof.span bfSrc) (Prof.properPaddedInverse bfSrc) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span bfSrc) (Prof.properPaddedInverse bfSrc) jtSeries) 4 4
            (1 + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span bfSrc) (Prof.properPaddedInverse bfSrc) jtSeries)
            (Prof.span bfSrc - 1) (Prof.span bfSrc - 1) (1 + 1) *ᵥ x) ∧
    ((∃ a l, LargeComp bfSrc 4 1 a l) → ¬ CoverHead bfSrc 4 1 4 →
      ∀ x, rhoRow 1 (boardW (Prof.span bfSrc) (Prof.properPaddedInverse bfSrc) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span bfSrc) (antiT (Prof.properPaddedInverse bfSrc)) jtSeries) 4 4
            (1 + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span bfSrc) (antiT (Prof.properPaddedInverse bfSrc)) jtSeries)
            (Prof.span bfSrc - 1) (Prof.span bfSrc - 1) (1 + 1) *ᵥ x) ∧
    CellBlocksCount bfSrc bfSrc 4 1 :=
  lem_cell_blocks_paper_final (f := (compProfile bfSrc_comp).schur)
  (P₁ := bfSrc) (P₂ := bfSrc) p4K' rfl bfChart_properLegal.1 bfChart_isChartOf
  bfChart_properLegal.2 bfMark_width bfSrc_span_D (by norm_num) (by norm_num) p4K'_span
  p4K'_cuts.1 p4K'_cuts.2 bfSrc_words.1 bfSrc_words.2 bfSrc_cells_unique bfSrc_Kwin

end SkewRestorationClock.Cell
