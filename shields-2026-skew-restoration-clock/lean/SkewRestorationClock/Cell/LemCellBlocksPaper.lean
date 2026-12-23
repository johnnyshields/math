/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.LemCellBlocks
import SkewRestorationClock.Cell.SourceCellBlocksK
import SkewRestorationClock.Cell.FreeFirstAll
import SkewRestorationClock.Cell.CellCorner

/-!
# `lem:cell-blocks` in the cell setting, all assertions

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`), under the hypotheses of `sec:cell`: a chart source `P₁` of pitch `p` and width
`w < p`, a Schur mate `P₂` whose large components are translates of the cell `K`
(`hcells`, `hKwin`) and whose first and last `p` letters are those of `K` (`hini`, `hterm`).

`lem_cell_blocks_paper_all` collects:

1. `eq:cell-blocks` at every cell of the mate (`CellBlocksAt`) and at every source occurrence;
2. free heads of the mate have their two cuts (`FreeHeadCuts`);
3. `eq:free-first`, split by the pattern of the two end heads: first free with the last head
   covered (read `+`, `hFreeP`), first covered with the last free (read `-`, `hFreeT`), and both
   free (reads `+` and `-`, the matched-border form with `H_D(1) = H_D(M' - 1) = 1`);
4. the starts count `CellBlocksCount`: the numbers of starts at each position in the two reads
   together agree.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Strip SkewRestorationClock.Compensation Matrix
  PowerSeries

/-- **`lem:cell-blocks`, all four assertions, in the cell setting.** -/
theorem lem_cell_blocks_paper_all {r kk p w M' : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (K : Profile kk) (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal)
    (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M') (hw : w < p) (hsK : Prof.span K = p + w)
    (c1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (c2 : IsCut (Prof.properPaddedInverse K) p)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    -- `eq:cell-blocks` at the cells of the mate
    (∀ g₂ (hgs : g₂ + (p + w) ≤ Prof.span P₂),
        IsPosComp (profRows P₂, profCols P₂) g₂ (g₂ + (p + w)) →
          CellBlocksAt P₂ K p w hsK g₂ hgs) ∧
    -- `eq:cell-blocks` at the occurrences of the source
    (∀ (s : ℕ) (St : Setting p w s f P₁ P₂), s = p + w → ∀ (k : ℕ) (hk : k < St.O₁.r)
        (hsK' : Prof.span (compProfile (St.O₁.flags.comp k hk)) = p + w)
        (hgs : St.O₁.a (k + 1) + (p + w) ≤ Prof.span P₁),
        CellBlocksAt P₁ (compProfile (St.O₁.flags.comp k hk)) p w hsK' (St.O₁.a (k + 1)) hgs) ∧
    -- free heads have their two cuts
    FreeHeadCuts (Prof.properPaddedInverse P₂) p w (M' + 1) (CoverHead P₂ p w) ∧
    -- `eq:free-first`, read `+`, first head free and the last head covered
    (((¬ ∃ l, LargeComp P₂ p w 1 l) ∧ ∃ a l, LargeComp P₂ p w a l ∧ a + l = (M' + 1) - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x) ∧
    -- `eq:free-first`, read `-`, first head covered and the last head free
    (((∃ l, LargeComp P₂ p w 1 l) ∧ ¬ ∃ a l, LargeComp P₂ p w a l ∧ a + l = (M' + 1) - 1) →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x) ∧
    -- `eq:free-first`, read `+`, both end heads free
    (∀ (s : ℕ) (St : Setting p w s f P₁ P₂), s = p + w → heightB χ.D 1 = 1 →
        heightB χ.D (M' - 1) = 1 → (¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l) →
        ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
              (w + 1) *ᵥ x =
            Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
              (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x) ∧
    -- `eq:free-first`, read `-`, both end heads free
    (∀ (s : ℕ) (St : Setting p w s f P₁.rotate P₂.rotate), s = p + w → heightB χ.D 1 = 1 →
        heightB χ.D (M' - 1) = 1 → (¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l) →
        ∀ x, rhoRow w (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
            jtSeries) ⬝ᵥ x = 0 →
          Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
              jtSeries) p p (w + 1) *ᵥ x =
            Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
              jtSeries) (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) *ᵥ x) ∧
    -- the starts count
    CellBlocksCount P₁ P₂ p w := by
  obtain ⟨hmate, hcellP, hboth⟩ := lem_cell_blocks_mate (f := f) K hS hχ hch hper hwid hM hM1 hw
    hsK c1 c2 hini hterm hcells hKwin
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hsp : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hp0 : 0 < p := by omega
  refine ⟨hcellP, ?_, hmate, hFreeP_of_border_data_all K hS hχ hch hper hwid hM hsK hini hterm
    hcells hKwin, hFreeT_of_border_data_all K hS hχ hch hper hwid hM hsK hini hterm hcells hKwin,
    hboth, ?_, cellBlocksCount_of_cells K hS (by rw [hsp]; positivity) hp0 hw hcells hKwin⟩
  · intro s St hs k hk hsK' hgs
    exact source_cell_blocksK hχ hch hper hwid hM hM1 hw St hs hk hsK' hgs
  · intro s St hs hh1 hh hfree
    exact freeFirst_chart_source_turn_closed hS hχ hch hper hwid hM hM1 hw hh1 hh St hs hfree

end SkewRestorationClock.Cell
