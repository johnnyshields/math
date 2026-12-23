/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellEitherBorderNW.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.HiniRot
import SkewRestorationClock.Cell.AdmCellEitherSplitFirst
import SkewRestorationClock.Cell.AdmCellEitherSplitNW
import SkewRestorationClock.Cell.TotalsFor
import SkewRestorationClock.Cell.AdmCellEitherReducedFirst
import SkewRestorationClock.Cell.AdmCellEitherReducedNW
import SkewRestorationClock.Cell.AdmCellEitherBorderFirst

/-!
# `prop:admission` in the cell setting, either read, with the free-first inputs from the border data

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

`prop_admission_cell_either_border_first` is `prop_admission_cell_either_split_first` with the one-start inputs
`hFreeT`, `hFreeP` replaced by `hsrcP`, `hsrcM`: the head sums of the source borders on `R_0`
(`SourceHeadSums`) for the `Setting`s of a cell of the mate in the read and in the half-turn
(`hFreeP_of_border_data`, `hFreeT_of_border_data`).

The word hypotheses `hwF`, `hwL` of the original statements are replaced by `hib : HiniBlocks P₁ P₂ hspan w` (the initial blocks of the two reads); each statement is otherwise that of its original.

The totals `hTot`, `hTotU` (`HTot`, `HTotU`: `MateTotals`, `MateTotalsUnit` on the board data of the source and the mate, under the premise of the branch) are inputs of the first-words chain that are not derived here; `hTotR`, `hTotUR` are the same for the half-turned pair.

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem prop_admission_cell_either_border_nw {r kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk1 : 1 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w) (hKk : 1 ≤ kK) (hconn : SkewGluing.IsConnectedSkew K.cells)
    (hc1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (hcp : IsCut (Prof.properPaddedInverse K) p)
    (hWA : Windows.WindowsAgree p K.cells P₂.cells)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hTot : HTot P₁ P₂ hspan p w)
    (hTotR : HTot P₁.rotate P₂.rotate (rot_hspan hspan) p w)
    (hUnit : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    -- the source corners at the windows `j p`, `2 ≤ j < k`
    (hcasesD : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
      (d : Fin (w + 1)), 0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ((∀ j, 2 ≤ j → j < k →
        Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0) ∨
        ∃ j₀, 2 ≤ j₀ ∧ j₀ < k ∧
          Operators.blk (castBoard P₂ hspan) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
          ∀ j, 2 ≤ j → j < j₀ →
        Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0))
    (hlastCol : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
        (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) p p (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (M * p) (M * p)
            (w + 1)) x (Fin.last w) = 0)
    -- the unit and stop inputs at the half-turned data
    (hUnitR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    (hcasesDR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤ ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (d : Fin (w + 1)), 0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ((∀ j, 2 ≤ j → j < k →
        Operators.blk (Prof.properPaddedInverse P₁.rotate) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁.rotate)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0) ∨
        ∃ j₀, 2 ≤ j₀ ∧ j₀ < k ∧
          Operators.blk (castBoard P₂.rotate (rot_hspan hspan)) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0 ∧
          ∀ j, 2 ≤ j → j < j₀ →
        Operators.blk (Prof.properPaddedInverse P₁.rotate) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
        Operators.blk (antiT (Prof.properPaddedInverse P₁.rotate)) (j * p) (j * p) (w + 1) 0
          (Fin.last w) = 0))
    (hlastColR : ∀ (D : EnterBoardData (Prof.span P₁.rotate) w p), D.LF = Prof.properPaddedInverse P₁.rotate →
      D.LH = castBoard P₂.rotate (rot_hspan hspan) → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < (d : Fin (Prof.span P₁.rotate + 1)) →
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁.rotate + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁.rotate + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁.rotate + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
        (Operators.blk (projOp (Prof.span P₁.rotate) (castBoard P₂.rotate (rot_hspan hspan)) jtSeries) p p
            (w + 1) -
          Operators.blk (projOp (Prof.span P₁.rotate) (castBoard P₂.rotate (rot_hspan hspan)) jtSeries)
            (M * p) (M * p) (w + 1)) x (Fin.last w) = 0)
    (hsrcP : ∀ {s : ℕ} {f : Lambda} (St : Setting p w s f P₁ P₂), s = p + w →
      SourceHeadSums St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1)))
    (hsrcM : ∀ {s : ℕ} {f : Lambda} (St : Setting p w s f P₁.rotate P₂.rotate), s = p + w →
      SourceHeadSums St
        (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
        (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
            jtSeries) (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) +
          Operators.blk (projOp (Prof.span P₂.rotate)
            (antiT (Prof.properPaddedInverse P₂.rotate)) jtSeries)
            (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1)))
    :
    AdmitsLegalMark p w K.cells := by
  classical
  obtain ⟨hiniB, htermB⟩ := words_of_WA P₂ K (by
      obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
      rw [hwid] at hwp; exact hwp) hsK (by
      obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
      rw [hM, hwid] at hspF; rw [hM] at hM2
      have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      omega) hWA
  have hFreeT := hFreeT_of_border_data K hS hχ hch hper hwid hM hsK hiniB htermB hcells hKwin hsrcM
  have hFreeP := hFreeP_of_border_data K hS hχ hch hper hwid hM hsK hiniB htermB hcells hKwin hsrcP
  by_cases hk2 : 2 ≤ k
  · by_cases hplain : Operators.blk (castBoard P₂ hspan) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0
    · exact prop_admission_cell_turn_split_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hKk hconn hc1 hcp
        hWA hcells hKwin hearlyP hearlyT hattain hTotR hplain hUnitR hcasesDR hlastColR
    · obtain ⟨hini, hterm⟩ := words_of_WA P₂ K (by
          obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
          rw [hwid] at hwp; exact hwp) hsK (by
          obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
          rw [hM, hwid] at hspF; rw [hM] at hM2
          have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
          have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
          omega) hWA
      refine prop_admission_cell_split_nw K hS hχ hch hper hwid hM hspan hk1 hkM hsK hKk hconn hc1 hcp
        hWA hcells hKwin hearlyP hearlyT hattain hTot hUnit hcasesD hlastCol ?_ hFreeT hFreeP
      exact hSpan_of_cell K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells hKwin
        hearlyP hearlyT hattain
        (fun D hLF hLH eF heF hwF' d hd0 hdw hab hdiff hc => absurd hc hplain)
  · exact prop_admission_cell_one_free_chain_nw K hS hχ hch hper hwid hM hspan (by omega) hkM hsK hKk hconn hc1
      hcp hWA hcells hKwin hearlyP hearlyT hattain hFreeT hFreeP




end SkewRestorationClock.Cell
