/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.LemCellBlocksPaper
import SkewRestorationClock.Cell.FreeFirstExist

/-!
# `lem:cell-blocks` in the cell setting, with `eq:free-first` for every free first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`), under the hypotheses of `sec:cell`.  `lem_cell_blocks_paper_final` is
`lem_cell_blocks_paper_all` with `eq:free-first` stated for every read whose first internal head is
free, as in the paper: no height hypothesis on the outer and no `Setting` argument.  The mate has a
large component (a cell, the one whose window is `K`): `hex`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Strip SkewRestorationClock.Compensation Matrix
  PowerSeries

theorem lem_cell_blocks_paper_final {r kk p w M' : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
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
    -- `eq:free-first`, read `+`, first head free
    ((∃ a l, LargeComp P₂ p w a l) → ¬ CoverHead P₂ p w 1 →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x) ∧
    -- `eq:free-first`, read `-`, first head free (the last head of the read `+`)
    ((∃ a l, LargeComp P₂ p w a l) → ¬ CoverHead P₂ p w M' →
      ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) p p
            (w + 1) *ᵥ x =
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x) ∧
    -- the starts count
    CellBlocksCount P₁ P₂ p w := by
  obtain ⟨hmate, hcellP, -⟩ := lem_cell_blocks_mate (f := f) K hS hχ hch hper hwid hM hM1 hw
    hsK c1 c2 hini hterm hcells hKwin
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hsp : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hp0 : 0 < p := by omega
  refine ⟨hcellP, ?_, hmate, ?_, ?_,
    cellBlocksCount_of_cells K hS (by rw [hsp]; positivity) hp0 hw hcells hKwin⟩
  · intro s St hs k hk hsK' hgs
    exact source_cell_blocksK hχ hch hper hwid hM hM1 hw St hs hk hsK' hgs
  · rintro ⟨a, l, hl⟩ hn
    exact hFreeP_of_exists_cell K hS hχ hch hper hwid hM hsK hini hterm hcells hKwin
      ⟨fun ⟨l', hl'⟩ => hn ⟨1, l', hl', le_rfl, by omega⟩, a, l, hl⟩
  · rintro ⟨a, l, hl⟩ hn
    exact hFreeT_of_exists_cell K hS hχ hch hper hwid hM hsK hini hterm hcells hKwin
      ⟨⟨a, l, hl⟩, fun ⟨a', l', hl', he⟩ => hn ⟨a', l', hl', by omega, by omega⟩⟩

end SkewRestorationClock.Cell
