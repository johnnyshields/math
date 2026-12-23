/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitClosedNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.UniqUnitClosed
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.UniqUnitFinalFirst
import SkewRestorationClock.Cell.UniqUnitFinalNW
import SkewRestorationClock.Cell.UniqUnitFinalSpanFirst
import SkewRestorationClock.Cell.UniqUnitFinalSpanNW
import SkewRestorationClock.Cell.UniqLastColFirst
import SkewRestorationClock.Cell.UniqLastColNW
import SkewRestorationClock.Cell.UniqUnitClosedFirst

/-!
# The `0`-diagonal of `lem:unique-end` in the cell setting, closed

Formalizes `shields-2026-skew-restoration-clock.tex`, «Heads» (`lem:unique-end`, `d = 0`) and «Admitting a mark
on a single copy» (`prop:admission`).

`uniqueEndDiag_unit_closed_first`: `hUnit` of `prop_admission_two_free` (`SrcAbove D 0 → SrcDiffer D 0 → UniqueEndDiag D 0`)
in the cell setting, from `StopCases` alone: the last-column input `hlastU` is `hlastCol_of_cell_first` at `d = 0`, and the
agreement of the mate first rows before the stop (`hrzj2`) is `mate_rows_agree_before_stop` from the neutral source
heads (`source_blocks_neutral_of_cell`).  The stop is the earliest cell start `k` (`uniqueEndDiag_unit_final_first`) or the
least spanning head `j₀` (`uniqueEndDiag_unit_spanning_first`).

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

set_option maxHeartbeats 3200000 in
theorem uniqueEndDiag_unit_closed_nw {r kk p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K)))
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l))
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k)
    (hTotU : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)), MateTotalsUnit D heF hwF')
    (hwpos : 0 < w)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan)
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (hA : SrcAbove D heF hwF' 0) (hD : SrcDiffer D heF hwF' 0)
    (hcases : StopCases P₁ P₂ hspan p w k) :
    UniqueEndDiag D 0 := by
  classical
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
  have hfr := free_before_start hearlyP hearlyT
  have hED := freeEnterData_of_chart hS hχ hch hper hwid hM hspan hfc hsp₂
  -- the source corners at the head `1`
  have hlast0 : (0 : ℕ) < (Fin.last w : ℕ) := by simp; omega
  have hc1P : Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) 0 (Fin.last w) = 0 := by
    have h := (hA (Fin.last w) hlast0).1
    rw [one_mul, ← hLF]; exact h
  have hc1T : Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1) 0
      (Fin.last w) = 0 := by
    have h := (hA (Fin.last w) hlast0).2
    rw [one_mul, ← hLF]; exact h
  have hrow1 : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      Operators.blk (Prof.properPaddedInverse P₁) (1 * p) (1 * p) (w + 1) 0 y = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (1 * p) (1 * p) (w + 1) 0 y = 0 :=
    fun y hy => ⟨by have h := (hA y hy).1; rw [one_mul, ← hLF]; exact h,
      by have h := (hA y hy).2; rw [one_mul, ← hLF]; exact h⟩
  have hrS : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0 := fun y hy => (hA y hy).1
  have hrT : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0 := fun y hy => (hA y hy).2
  have hlastU : ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) < w →
      (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) -
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1)) x
        (Fin.last w) = 0 := fun x _ hx =>
    hlastCol_of_cell_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells hKwin hearlyP
      hearlyT hattain hwpos D hLF hLH heF hwF' hrS hrT x (by omega)
  rcases hcases with hcorn | ⟨j₀, hj₀, hj₀k, hspanning, hcorn⟩
  · have hneut := source_blocks_neutral_of_cell hS hχ hch hper hwid hM hspan hk2 hkM hfc hsp₂ hfr
      hwpos hc1P hc1T hcorn
    have hrzj2 : ∀ j, 2 ≤ j → j < k → ∀ i : Fin (w + 1), 0 < (i : ℕ) →
        (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
            (w + 1)) 0 i = 0 := fun j hj2 hjk i hi =>
      mate_rows_agree_before_stop hspan hED hfr (by omega) hneut hrow1 j (by omega) hjk i hi
    exact uniqueEndDiag_unit_final_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells hKwin
      hearlyP hearlyT hattain hTotU hwpos D hLF hLH heF hwF' hA hD hrzj2 hlastU
  · have hneut := source_blocks_neutral_of_cell (k := j₀) hS hχ hch hper hwid hM hspan hj₀
      (by omega) hfc hsp₂ (fun i h1 h2 => hfr i h1 (by omega)) hwpos hc1P hc1T hcorn
    have hrzj2 : ∀ j, 2 ≤ j → j < j₀ → ∀ i : Fin (w + 1), 0 < (i : ℕ) →
        (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
          Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
            (w + 1)) 0 i = 0 := fun j hj2 hjk i hi =>
      mate_rows_agree_before_stop (k := j₀) hspan hED (fun i h1 h2 => hfr i h1 (by omega))
        (by omega) hneut hrow1 j (by omega) hjk i hi
    exact uniqueEndDiag_unit_spanning_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells
      hKwin hearlyP hearlyT hattain hTotU hwpos D hLF hLH heF hwF' hA hD j₀ hj₀ hj₀k hspanning
      hrzj2 hlastU


end SkewRestorationClock.Cell
