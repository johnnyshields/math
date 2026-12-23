/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqAdmSpanningNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.UniqAdmSpanning
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.UniqSpanStopFirst
import SkewRestorationClock.Cell.UniqSpanStopNW
import SkewRestorationClock.Cell.UniqSpanStopAtFirst
import SkewRestorationClock.Cell.UniqSpanStopAtNW
import SkewRestorationClock.Cell.UniqAdmSpanningFirst

/-!
# The stop branch of `prop:admission` with a spanning head as the stop

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "Otherwise stop at the first `k ≥ 2` with `X_k = 0`, at latest at `a` [...]  A spanning
pair is a stop by the residue proof of `lem:span-head`."

`firstRowStop_of_cell_spanning_first` is `firstRowStop_of_cell_final_first` with the stop at a head `j₀`,
`2 ≤ j₀ < k`, whose plain mate corner is nonzero (`stopAt_of_spanning_cell_first`, `lem_free_stop_at_spanning_first`)
instead of the earliest cell start `k`; the source corners vanish before `j₀` (`hcorn`).

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

variable {m w s : ℕ}


theorem firstRowStop_of_cell_spanning_nw {r kk p w M k d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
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
    (hTot : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d c : ℕ), 0 < d → c + d = w →
      MateTotals D heF hwF' d c)
    (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d)
    (hlo1 : LargestOnceAt (Prof.properPaddedInverse P₁) (antiT (Prof.properPaddedInverse P₁))
      (1 * p) w d)
    (j₀ : ℕ) (hj₀ : 2 ≤ j₀) (hj₀k : j₀ < k)
    (hspanning : Operators.blk (castBoard P₂ hspan) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0)
    (hcorn : ∀ j, 2 ≤ j → j < j₀ →
      Operators.blk (Prof.properPaddedInverse P₁) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (antiT (Prof.properPaddedInverse P₁)) (j * p) (j * p) (w + 1) 0
        (Fin.last w) = 0)
    (hnsP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0)
    (hnsM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan)
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (hne : (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 ⟨d, by omega⟩ ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 ⟨d, by omega⟩)
    (hlastCol : ∀ x : Fin (w + 1), 0 < (x : ℕ) → (x : ℕ) + d < w →
      (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) -
        Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1)) x
        (Fin.last w) = 0) :
    FirstRowStop D := by
  classical
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
  have hlo : ∀ j, 1 ≤ j → j < j₀ → LargestOnceAt (Prof.properPaddedInverse P₁)
      (antiT (Prof.properPaddedInverse P₁)) (j * p) w d :=
    hlo_of_neutral_heads hS hχ hch hper hwid hM hspan hj₀ (by omega) hfc hsp₂
      (fun i h1 h2 => free_before_start hearlyP hearlyT i h1 (by omega)) (by omega) hlo1 hcorn
  have hwid' : χ.ω.width = w := hwid
  have hMk : k < span χ.D := by rw [hM]; exact hkM
  have hw0 : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  have hdw : d < w + 1 := by omega
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  -- the stop at the spanning head
  have hstop : StopAt D j₀ := stopAt_of_spanning_cell_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini
    hterm hcells hKwin hearlyP hearlyT hattain (by omega) hj₀ hj₀k hspanning D hLF hLH
  -- the run
  have hfs : ∀ k', 2 ≤ k' → StopAt D k' →
      (devOf (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (1 * p) (1 * p) (w + 1)) *ᵥ
          mono w w) ⟨c, by omega⟩ = 0 := by
    intro k' _ _
    rw [hLH]
    exact lem_free_stop_at_spanning_nw K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells
      hKwin hearlyP hearlyT hattain hcd hc hj₀ hj₀k hlo hnsP hnsM hspanning
  have hrun := hrun_of_free_stop D (by omega) hfs
  have hnsP' : Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) 0 (Fin.last w) = 0 := by
    have h1 := hnsP
    rw [one_mul, ← hLH] at h1
    exact h1
  have hcount : StartCountsOff D heF hwF' d := startCountsOff_of_cell_noWords K hS hχ hch hper hwid hM
    hspan hk2 hkM hsK hini hterm hcells hKwin hearlyP hearlyT hattain hcd hc hd
    D hLF hLH heF hwF' (fun y hy => hrS y hy) (fun y hy => hrT y hy)
    hnsP' hlastCol (hrun j₀ hj₀ hstop)
    (hTot D hLF hLH heF hwF' d c hd hcd)
  have hcb : IsCut D.LH (M * p) := by rw [hLH]; exact cbM
  have hpD : PairedEndEq D (M * p) := by
    intro x hx
    rw [hLH] at hx ⊢
    exact hpE x hx
  have hcP : Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (M * p) (M * p) (w + 1) 0 (Fin.last w) := by
    have h1 := hnsP
    rw [one_mul, ← hLH] at h1
    rw [terminal_corner_zero D.hH D.hlastH (by omega : M * p + w = Prof.span P₁)]
    exact h1
  have hcM : Operators.blk (projOp (Prof.span P₁) (antiT D.LH) jtSeries) p p (w + 1) 0
        (Fin.last w) =
      Operators.blk (projOp (Prof.span P₁) (antiT D.LH) jtSeries) (M * p) (M * p) (w + 1) 0
        (Fin.last w) := by
    obtain ⟨hH', h0H', -⟩ := board_antiT D.hH D.h0H D.hlastH
    have h1 := hnsM
    rw [one_mul, ← hLH] at h1
    rw [terminal_corner_zero_turn D.hH D.h0H (by omega : M * p + w = Prof.span P₁)]
    exact h1
  exact firstRowStop_of_data_diag D hw0 (b := M * p) (by omega) hcd hc hd hdw hcb hpD he hweak heF hwF'
    hrS hrT hne (by rw [hLH]; simpa only [one_mul] using hfreeP) (by rw [hLH]; simpa only [one_mul] using hfreeM) hcP hcM (uniqueEndDiag_of_source_once_off D hw0 hd hdw he hweak heF hwF' hrS hrT
      (hcount e he hweak))
    hrun ⟨j₀, by omega, hstop⟩


end SkewRestorationClock.Cell
