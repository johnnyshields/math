/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/LemCellBlocks.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.CellBlocksPaper
import SkewRestorationClock.Cell.CrossFree
import SkewRestorationClock.Cell.FreeFirstChartClosed

/-!
# `lem:cell-blocks` in the cell setting of `lem:windows`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).  The setting is the cell setting of `lem_two_starts_paper`: a proper legal
chart of pitch `p` and width `w` of the source `P₁`, a Schur mate `P₂`, the diagram `K` of
`lem:windows` (span `p + w`, cuts after `w` and before `p`), the first and last `p`-windows of the
mate those of `K` (`hini`, `hterm`), and every large positive component of the mate a translate of
`K` (`hcells`, `hKwin`).  `lem_cell_blocks_mate` proves, in that setting:

* free heads have their two actual cuts (`freeHeadCuts_of_cells`);
* `eq:cell-blocks` for every cell of the mate, in both reads (`cell_blocks_paper`);
* `eq:free-first` in both reads at a `Setting` of the cell prime whose first internal head is not
  covered, with the heights `H_D(1) = H_D(M' - 1) = 1` (`freeFirst_chart_source_closed`).

The assertion about the number of starts is not part of this statement
(`Grid.CellBlocksCount` is its formal form); the source's own `eq:cell-blocks` is not either.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Compensation
  SkewRestorationClock.Words SkewRestorationClock.Grid Matrix PowerSeries Finset

/-- **The conclusion of `eq:cell-blocks` for the cell `[g₂, g₂ + p + w]` of the mate `PH`**: the end
heads `E` of the board of `K`, and the head blocks `B_a^σ`, `B_{a+1}^σ` of the mate's proper board
at the first and last head of the cell in both reads, with `ℓ`, `b_σ` the vectors of the lemma. -/
def CellBlocksAt {r' k : ℕ} (PH : Profile (r' + 1)) (K : Profile k) (p w : ℕ)
    (hsK : Prof.span K = p + w) (g₂ : ℕ) (hgs : g₂ + (p + w) ≤ Prof.span PH) : Prop :=
  ∃ E : EndHeads LambdaField w (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
      uSer jtSeries (antiT (Prof.properPaddedInverse PH))),
    E.A 1 = headA (p + w) w (castBoard K hsK) jtSeries ∧
    E.T 1 = headT (p + w) w p (castBoard K hsK) jtSeries ∧
    E.A (-1) = headA (p + w) w (antiT (castBoard K hsK)) jtSeries ∧
    E.T (-1) = headT (p + w) w p (antiT (castBoard K hsK)) jtSeries ∧
    ∃ Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      CellBlocksEq E Ba Ba1
        (lVec (Prof.properPaddedInverse PH) (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1))
          (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1))
          (jtSeries * uSer jtSeries (Prof.properPaddedInverse PH) *
            uSer jtSeries (antiT (Prof.properPaddedInverse PH))) p w)
        (fun σ => if σ = 1 then
            bVec jtSeries (Prof.properPaddedInverse PH) (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1))
              (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)) p w
          else bVec jtSeries (antiT (Prof.properPaddedInverse PH))
            (⟨g₂ + (p + w), by omega⟩ : Fin (Prof.span PH + 1)).rev
            (⟨g₂, by omega⟩ : Fin (Prof.span PH + 1)).rev p w) ∧
      Ba 1 = Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) g₂ g₂
        (w + 1) ∧
      Ba (-1) = Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH))
        jtSeries) (Prof.span PH - (g₂ + (p + w))) (Prof.span PH - (g₂ + (p + w))) (w + 1) ∧
      Ba1 1 = Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
        (g₂ + p) (g₂ + p) (w + 1) ∧
      Ba1 (-1) = Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH))
        jtSeries) (Prof.span PH - (g₂ + (p + w)) + p) (Prof.span PH - (g₂ + (p + w)) + p)
        (w + 1)

theorem cellBlocksAt_of_paper {F : Diagram} {χ : Chart} {p w : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hwid : χ.ω.width = w)
    {r r' k : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (K : Profile k) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PF = Prof.span PH) (hsK : Prof.span K = p + w)
    (c1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (c2 : IsCut (Prof.properPaddedInverse K) p)
    (hini : ∀ j, j < p → wordX PH.cells j = wordX K.cells j ∧ wordY PH.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX PH.cells (Prof.span PH - c) = wordX K.cells (p + w - c) ∧
      wordY PH.cells (Prof.span PH - c) = wordY K.cells (p + w - c))
    (g₂ : ℕ) (hgs : g₂ + (p + w) ≤ Prof.span PH)
    (hcomp₂ : IsPosComp (profRows PH, profCols PH) g₂ (g₂ + (p + w)))
    (hK₂c : ∀ x, 1 ≤ x → x ≤ p + w → (g₂ + x ∈ profCols PH ↔ x ∈ profCols K))
    (hK₂r : ∀ x, x < p + w → (g₂ + x ∈ profRows PH ↔ x ∈ profRows K)) :
    CellBlocksAt PH K p w hsK g₂ hgs :=
  cell_blocks_paper hχp hF hwid PF PH K v hFeq hS hm hsK c1 c2 hini hterm g₂ hgs hcomp₂ hK₂c hK₂r

/-- **`lem:cell-blocks` in the cell setting.** -/
theorem lem_cell_blocks_mate {r kk p w M' : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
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
    FreeHeadCuts (Prof.properPaddedInverse P₂) p w (M' + 1) (CoverHead P₂ p w) ∧
      (∀ g₂ (hgs : g₂ + (p + w) ≤ Prof.span P₂),
        IsPosComp (profRows P₂, profCols P₂) g₂ (g₂ + (p + w)) →
          CellBlocksAt P₂ K p w hsK g₂ hgs) ∧
      (∀ (s : ℕ) (St : Setting p w s f P₁ P₂), s = p + w → heightB χ.D 1 = 1 →
        heightB χ.D (M' - 1) = 1 → (¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l) →
        ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p
              (w + 1) *ᵥ x =
            Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
              (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x) := by
  have hspan : Prof.span P₁ = Prof.span P₂ := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    exact h1
  refine ⟨freeHeadCuts_of_cells K hS hχ hch hper hwid hM hsK hini hterm hcells hKwin, ?_, ?_⟩
  · intro g₂ hgs hcomp
    obtain ⟨hKc, hKr⟩ := hKwin g₂ hcomp
    exact cellBlocksAt_of_paper (F := P₁.cells) ⟨hχ, hper⟩ hch hwid P₁ P₂ K 0
      (by rw [SkewGluing.translate_zero]) hS hspan hsK c1 c2 hini hterm g₂ hgs hcomp hKc hKr
  · intro s St hs hh1 hh hfree
    exact freeFirst_chart_source_closed hS hχ hch hper hwid hM hM1 hw hh1 hh St hs hfree

end SkewRestorationClock.Cell
