/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqAdmOff.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.UniqSourceOff

/-!
# `prop:admission` for two free first heads, with the counts off the first row

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "Neither list contains zero, so the changes off the first row sum to zero. [...]
The double pole coefficient in `eq:top-square` makes their sum of squares zero, so each vanishes."

`prop_admission_two_free_off` is `prop_admission_two_free` with the start counts of the stop branch
stated as `StartCountsOff` (the totals over the positions `1, …, w`) instead of `StartCounts`.
`StartCounts` asserts that the plus reading of the mate has no start of the color at the local position
`0` of the first head (`startCounts_plus_no_start`), which fails at a color owned by the turned
reading; `StartCountsOff` holds at either orientation.

* `firstRowStop_of_data_diag` is `firstRowStop_of_data` with the `d`-diagonal of `lem:unique-end` as the
  hypothesis in place of the counts of starts.
* `firstRowStop_of_cell_off` is `firstRowStop_of_cell` with `StartCountsOff`
  (`uniqueEndDiag_of_source_once_off`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

variable {m w s : ℕ}

theorem firstRowStop_of_data_diag (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1) {b d c : ℕ}
    (hb : b + w = m) (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d) (hdw : d < w + 1)
    (cb : IsCut D.LH b) (hp : PairedEndEq D b)
    {e : D.CH ≃ D.IH}
    (he : ∀ c d : D.CH, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : D.CH, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((eF c : Fin (m + 1)) : ℕ) < ((eF d : Fin (m + 1)) : ℕ))
    (hwF : ∀ c : D.CF, ((c : Fin (m + 1)) : ℕ) ≤ ((eF c : Fin (m + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), d < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (hne : (HeadBoard.ofWindow heF hwF D.hF D.hws D.cF1 D.cF2).L 0 ⟨d, hdw⟩ ≠
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 ⟨d, hdw⟩)
    (hfreeP : ∀ x, rhoRow w (boardW m D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) *ᵥ x =
        Operators.blk (projOp m D.LH jtSeries) b b (w + 1) *ᵥ x)
    (hfreeM : ∀ x, rhoRow w (boardW m D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) *ᵥ x =
        Operators.blk (projOp m (antiT D.LH) jtSeries) b b (w + 1) *ᵥ x)
    (hcorP : Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp m D.LH jtSeries) b b (w + 1) 0 (Fin.last w))
    (hcorM : Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 (Fin.last w) =
      Operators.blk (projOp m (antiT D.LH) jtSeries) b b (w + 1) 0 (Fin.last w))
    (hUE : UniqueEndDiag D d)
    (hrun : ∀ k, 2 ≤ k → StopAt D k → ∀ Y, EnterOut m w s D.LH Y →
      (Y *ᵥ mono w w) ⟨c, by omega⟩ = 0)
    (hk : ∃ k, 1 ≤ k ∧ StopAt D k) : FirstRowStop D := by
  obtain ⟨hr1, hr2⟩ := firstRowSigAt_of_data D hd hdw he hweak heF hwF hrS hrT hne
  have hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 k -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 k = 0 :=
    fun k hk => sub_eq_zero.mpr (hr1 k hk)
  obtain ⟨p0, pc⟩ := pivot_of_data D hb hcd cb hp hfreeP hfreeM hcorP hcorM hrz
  exact ⟨d, c, hcd, hc, hd, hrz, sub_ne_zero.mpr hr2, p0, pc, hrun,
    hUE, hk⟩


theorem firstRowStop_of_cell_off {r kk p w M k d c : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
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
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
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
      ∑ k ∈ Finset.range w,
          (HeadBoard.ofWindow he hweak D.hH D.hws D.cH1 D.cH2).start E.s (k + 1) =
        ∑ k ∈ Finset.range w, (HeadBoard.ofWindow he hweak D.hH
          (by have := D.hws; omega : 0 + (w + 1) ≤ Prof.span P₁ + 1)
          (Strip.isCut_zero' D.LH) (by simpa using D.cH0)).start E.s (k + 1)) :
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
  have hini' := hini_of_window_words P₁ P₂ hspan (by omega) hcw.1 hcw.2
    (by have := D.cH0; rw [hLH] at this; exact this)
    (by have := D.cK0; rw [hLH] at this; exact this) hwF hwL
  obtain ⟨sP, sM⟩ := chart_source_rows_initial ⟨hχ, hper⟩ hch P₁ 0
    (SkewGluing.translate_zero).symm (j := k) (by omega) hMk
  rw [hwid] at sP sM
  have hstart := cellStart_of_setting K hS hχ hch hper hwid hM hspan hk2 hkM hsK hini hterm hcells
    hKwin hearlyP hearlyT hattain
  have hstop : StopAt D k := by
    refine stopAt_of_starts D hw0 (by rw [hLF, hLH]; exact hini'.1) (by rw [hLF, hLH]; exact hini'.2)
      (by rw [hLF]; exact sP) (by rw [hLF]; exact sM) ?_
    rw [hLH]; exact hstart
  -- the run
  have hfs : ∀ k', 2 ≤ k' → StopAt D k' →
      (devOf (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) (1 * p) (1 * p) (w + 1)) *ᵥ
          mono w w) ⟨c, by omega⟩ = 0 := by
    intro k' _ _
    rw [hLH]
    exact lem_free_stop_chart_final K hS hχ hch hper hwid hM hspan hcd hc hk2 hkM hsK hini hterm
      hcells hKwin hearlyP hearlyT hattain hlo hwF hwL hnsP hnsM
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
  exact firstRowStop_of_data_diag D hw0 (b := M * p) (by omega) hcd hc hd hdw hcb hpD he hweak heF hwF'
    hrS hrT hne (by rw [hLH]; simpa only [one_mul] using hfreeP) (by rw [hLH]; simpa only [one_mul] using hfreeM) hcP hcM (uniqueEndDiag_of_source_once_off D hw0 hd hdw he hweak heF hwF' hrS hrT
      (honce e he hweak))
    hrun ⟨k, by omega, hstop⟩


theorem prop_admission_two_free_off {r kk kK p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kK)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M)
    (hspan : Prof.span P₂ = Prof.span P₁) (hk2 : 2 ≤ k) (hkM : k < M)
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
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j))
    -- the unit branch: the `0`-diagonal of `lem:unique-end`
    (hUnit : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)),
      SrcAbove D heF hwF' 0 → SrcDiffer D heF hwF' 0 → UniqueEndDiag D 0)
    -- the stop branch: the greatest signature at each earlier window and the start counts
    (hStop : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → (d : ℕ) < w → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      (∀ j, 1 ≤ j → j < k → LargestOnceAt (Prof.properPaddedInverse P₁)
        (antiT (Prof.properPaddedInverse P₁)) (j * p) w d) ∧ StartCountsOff D heF hwF' d ∧
      Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) 0 (Fin.last w) = 0 ∧
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
        (1 * p) (w + 1) 0 (Fin.last w) = 0)
    -- the spanning first head: the inclusion
    (hSpan : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)) (d : Fin (w + 1)),
      0 < (d : ℕ) → w ≤ (d : ℕ) → SrcAbove D heF hwF' d → SrcDiffer D heF hwF' d →
      Incl w p (by have := D.hws; omega) D.hws D.CH D.IH)
    -- the tied branch: the pole argument of `lem:tied`
    (hTied : ∀ (D : EnterBoardData (Prof.span P₁) w p), D.LF = Prof.properPaddedInverse P₁ →
      D.LH = castBoard P₂ hspan → ∀ {eF : D.CF ≃ D.IF}
      (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
      (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
        ((eF c : Fin (Prof.span P₁ + 1)) : ℕ)), SourceTied D heF hwF' →
      Incl w p (by have := D.hws; omega) D.hws D.CH D.IH) :
    AdmitsLegalMark p w K.cells := by
  classical
  obtain ⟨hini, hterm⟩ := words_of_WA P₂ K (by
      obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
      rw [hwid] at hwp; exact hwp) hsK (by
      obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
      rw [hM, hwid] at hspF; rw [hM] at hM2
      have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      omega) hWA
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hM] at hM2
  rw [hwid] at hwp
  have hsp : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hsp₂ : Prof.span P₂ = M * p + w := hspan.trans hsp
  have hfr := free_before_start hearlyP hearlyT 1 le_rfl (by omega)
  -- the board data of the first internal head
  have hD1 : ∃ D : EnterBoardData (Prof.span P₁) χ.ω.width (1 * p),
      D.LF = Prof.properPaddedInverse P₁ ∧ D.LH = castBoard P₂ hspan := by
    have hfc' : FreeHeadCuts (castBoard P₂ hspan) p χ.ω.width (span χ.D)
        (CoverHead P₂ p w) := by rw [hwid, hM]; exact hfc
    exact enterBoardData_of_chart_at ⟨hχ, hper⟩ hch P₁ P₂ 0 (SkewGluing.translate_zero).symm hS hspan
      hfc' (j := 1) le_rfl (by rw [hM]; omega) not_cover_zero hfr.1
      (by rw [hM]; exact hfr.2) (by rw [hM]; exact not_cover_top hsp₂)
  subst hwid
  subst hM
  obtain ⟨D1, hF1, hH1⟩ := hD1
  obtain ⟨D, hLF, hLH⟩ := enterData_cast (one_mul p) D1
  rw [hF1] at hLF
  rw [hH1] at hLH
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span P₁ + 1 := by have := D.hws; omega
  obtain ⟨eF, heF, hwF'⟩ := Windows.exists_sorted_weak_pairing D.hF
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  have hmain : FirstRowZero D ∨ FirstRowUnit D ∨ FirstRowSingle D ∨ FirstRowStop D ∨
      TiedIncl D hw0 := by
    rcases signature_dichotomy
      (fun y => (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y)
      (fun y => (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y) with h0 | ⟨d, hd0, hd, hne⟩
    · by_cases h00 : (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 0 =
          (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
            (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 0
      · exact Or.inl (Compensation.firstRowZero_of_source D he hweak heF hwF'
          (fun y hy => (h0 y hy).1) (fun y hy => (h0 y hy).2) h00)
      · right; left
        have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span P₁ →
            ∃ Dk : DerL, IsVariation Dk (Prof.span P₁) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
          fun k hk1 hkm => by
            obtain ⟨Dk, hD⟩ := Ribbon.exists_variation (Prof.span P₁) k hk1 hkm
            exact ⟨Dk, hD⟩
        obtain ⟨hvP, hvM⟩ := mate_row0_vanish (d := 0) he hweak D.hH D.h0H D.hlastH heF hwF' D.hF
          D.h0F D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0
          D.cK0 D.cF0 D.cG0 hvar (fun y hy => (h0 y hy).1) (fun y hy => (h0 y hy).2)
        have hrz := firstRowSigAt_agree_of_bare D.LH (d := 0) D.hws D.cH1 D.cH2 D.cK1 D.cK2 hvP hvM
        exact ⟨hrz, hUnit D hLF hLH heF hwF' (fun y hy => h0 y hy) h00⟩
    · by_cases hdd : (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 d =
          (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
            (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 d
      · -- tied
        refine Or.inr (Or.inr (Or.inr (Or.inr (hTied D hLF hLH heF hwF' ?_))))
        refine ⟨d, hd0, hd, hdd, ?_⟩
        rcases hne with h | h
        · exact h
        · rw [hdd]; exact h
      · by_cases hdw : (d : ℕ) < χ.ω.width
        · right; right; right; left
          obtain ⟨hlo, hcount, hnsP, hnsM⟩ := hStop D hLF hLH heF hwF' d hd0 hdw (fun y hy => hd y hy) hdd
          exact firstRowStop_of_cell_off K hS hχ hch hper rfl rfl hspan hk2 hkM hsK hini hterm hcells
            hKwin hearlyP hearlyT hattain hwF hwL
            (c := χ.ω.width - d) (d := d) (by omega) (by omega) hd0 hlo hnsP hnsM D hLF hLH heF
            hwF' (fun y hy => (hd y hy).1) (fun y hy => (hd y hy).2) hdd hcount
        · exact Or.inr (Or.inr (Or.inr (Or.inr
            (hSpan D hLF hLH heF hwF' d hd0 (by omega) (fun y hy => hd y hy) hdd))))
  exact admission_of_profiles_none' P₁ P₂ K hKk hspan hp2 hwp (b := span χ.D * p)
    (by have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega); omega)
    (by omega) hw0 D hLH hmain (by rw [hLH]; exact cbM)
    (by rw [hLH]; simpa only [one_mul] using hfreeP) hconn hsK hc1 hcp hWA


end SkewRestorationClock.Cell
