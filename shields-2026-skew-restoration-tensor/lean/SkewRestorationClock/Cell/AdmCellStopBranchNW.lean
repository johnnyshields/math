/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmCellStopBranchNW.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.HiniRot
import SkewRestorationClock.Cell.FreeStopChartFinalFirst
import SkewRestorationClock.Cell.FreeStopChartFinalNW
import SkewRestorationClock.Cell.AdmCellStopBranch
import SkewRestorationClock.Cell.AdmCellStopBranchFirst
import SkewRestorationClock.Cell.TotalsFor

/-!
# The stop branch of `prop:admission` in the cell setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "For a top signature occurring once, [...] At `(c, w)` the first head agrees with the
initial cap by `lem:free-stop`."

`enterData_cast`: board data at the window `1 * p` is board data at `p`.
`firstRowStop_of_cell_first`: in the cell setting with the earliest start `k ≥ 2`, for the board data `D` of the
first head (`D.LF` the source board, `D.LH = castBoard P₂ hspan`) and a greatest first-row signature `d > 0`
with distinct entries at `d` and a nonspanning first head, `FirstRowStop D` (`firstRowStop_of_data`), the
inputs being: `eq:free-first`, the paired end equality and the free-head cuts derived from the setting
(`cellSetting_facts`); `hrun` from `lem_free_stop_chart_final_first` (a stop at the earliest start `k`, with a
greatest signature occurring once at each window `j p`, `j < k`: `hlo`); the stop `StopAt D k`
(`stopAt_of_starts`); the start counts `honce` of `lem:unique-end` for the colors of span `d`.

The word hypotheses `hwF`, `hwL` of the original statements are replaced by `hib : HiniBlocks P₁ P₂ hspan w` (the initial blocks of the two reads); each statement is otherwise that of its original.

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem firstRowStop_of_cell_nw {r kk p w M k d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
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
    (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d)
    (hlo : ∀ j, 1 ≤ j → j < k → LargestOnceAt (Prof.properPaddedInverse P₁)
      (antiT (Prof.properPaddedInverse P₁)) (j * p) w d)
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
    (honce : ∀ (e : D.CH ≃ D.IH)
      (he : ∀ c d : D.CH, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((e c : Fin (Prof.span P₁ + 1)) : ℕ) < ((e d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hweak : ∀ c : D.CH, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((e c : Fin (Prof.span P₁ + 1)) : ℕ)),
      ∀ E : PoleExp, (E.b : ℕ) = d →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).start E.s 0 +
        (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
          (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).start E.s 0 = 1 →
      ∑ l ∈ Finset.range (w + 1),
          (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s l =
        ∑ l ∈ Finset.range (w + 1), (HeadBoard.ofWindow he hweak D.hH
          (by have := D.hws; omega : 0 + (w + 1) ≤ Prof.span P₁ + 1)
          (Strip.isCut_zero' D.LH) (by simpa using D.cH0)).start E.s l ∧
        (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s 0 =
          (HeadBoard.ofWindow he hweak D.hH
            (by have := D.hws; omega : 0 + (w + 1) ≤ Prof.span P₁ + 1)
            (Strip.isCut_zero' D.LH) (by simpa using D.cH0)).start E.s 0) :
    FirstRowStop D := by
  classical
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hwid' : χ.ω.width = w := hwid
  have hMk : k < span χ.D := by rw [hM]; exact hkM
  have hw0 : 0 + (w + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  have hdw : d < w + 1 := by omega
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  -- the stop at the earliest start
  have hcw := chart_source_cut_w1 ⟨hχ, hper⟩ hch P₁ 0 (SkewGluing.translate_zero).symm
  rw [hwid] at hcw
  obtain ⟨sP, sM⟩ := chart_source_rows_initial ⟨hχ, hper⟩ hch P₁ 0
    (SkewGluing.translate_zero).symm (j := k) (by omega) hMk
  rw [hwid] at sP sM
  have hstart := cellStart_of_setting K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells
    hKwin hearlyP hearlyT hattain
  have hstop : StopAt D k := by
    refine stopAt_of_starts_nw D hw0
      (by rw [hLF]; exact sP) (by rw [hLF]; exact sM) ?_
    rw [hLH]; exact hstart
  -- the run
  have hfs : ∀ k', 2 ≤ k' → StopAt D k' →
      (devOf (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (1 * p) (1 * p) (w + 1)) *ᵥ
          mono w w) ⟨c, by omega⟩ = 0 := by
    intro k' _ _
    rw [hLH]
    exact lem_free_stop_chart_final_nw K hS hχ hch hper hwid hM hspan hcd hc hk2 hkM hsK hini hterm
      hcells hKwin hearlyP hearlyT hattain hlo hnsP hnsM
  have hrun := hrun_of_free_stop D (by omega) hfs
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
  exact firstRowStop_of_data D hw0 (b := M * p) (by omega) hcd hc hd hdw hcb hpD he hweak heF hwF'
    hrS hrT hne (by rw [hLH]; simpa only [one_mul] using hfreeP) (by rw [hLH]; simpa only [one_mul] using hfreeM) hcP hcM (honce e he hweak)
    hrun ⟨k, by omega, hstop⟩



end SkewRestorationClock.Cell
