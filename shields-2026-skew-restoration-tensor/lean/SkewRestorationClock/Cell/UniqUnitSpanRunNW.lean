/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/UniqUnitSpanRunNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.StopStartNW
import SkewRestorationClock.Cell.FreeStopChartStartRef
import SkewRestorationClock.Cell.UniqUnitSpanRun
import SkewRestorationClock.Cell.UniqFirstInputs
import SkewRestorationClock.Cell.UniqUnitSpanStopFirst
import SkewRestorationClock.Cell.UniqUnitSpanStopNW
import SkewRestorationClock.Cell.UniqUnitSpanRunFirst

/-!
# The run of `lem:free-stop` at `d = 0` with a spanning head as the stop

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`lem:free-stop`,
`prop:admission`).  `unit_run_of_spanning_first` is `unit_run_of_cell_first` with the stop at a head `j₀`, `2 ≤ j₀ < k`, whose
plain mate corner is nonzero, in place of the earliest cell start `k`.

The comparison of the first and last words of the source and of the mate, and the identification of their initial blocks (`HiniBlocks`), are not used: the stop and the heads are computed from the paired sums (`stopAt_of_starts_nw`, `hsrc_hm_at_window_nw`, `lem_free_stop_chart_start_ref`) and the initial-triple sum (`initial_triple_sum_all`) stands in for the identification.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

set_option maxHeartbeats 1600000 in
/-- **The run of `lem:free-stop` at `d = 0`: the `(w, w)` entry of every deviation of `lem:enter` vanishes.** -/
theorem unit_run_of_spanning_nw {r kk p w M k : ℕ} {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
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
    (hwpos : 0 < w)
    (D : EnterBoardData (Prof.span P₁) w p) (hLF : D.LF = Prof.properPaddedInverse P₁)
    (hLH : D.LH = castBoard P₂ hspan)
    {eF : D.CF ≃ D.IF}
    (heF : ∀ c d : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) < (d : Fin (Prof.span P₁ + 1)) →
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ) < ((eF d : Fin (Prof.span P₁ + 1)) : ℕ))
    (hwF' : ∀ c : D.CF, ((c : Fin (Prof.span P₁ + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span P₁ + 1)) : ℕ))
    (hrS : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF' D.hF D.hws D.cF1 D.cF2).L 0 y = 0)
    (hrT : ∀ y : Fin (w + 1), 0 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF')
        (board_antiT D.hF D.h0F D.hlastF).1 D.hws D.cG1 D.cG2).L 0 y = 0)
    (j₀ : ℕ) (hj₀ : 2 ≤ j₀) (hj₀k : j₀ < k)
    (hspanning : Operators.blk (castBoard P₂ hspan) (j₀ * p) (j₀ * p) (w + 1) 0 (Fin.last w) ≠ 0)
    (hrzj2 : ∀ j, 2 ≤ j → j < j₀ → ∀ i : Fin (w + 1), 0 < (i : ℕ) →
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
          (w + 1)) 0 i = 0)
    (hrd0 : (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
        (w + 1) -
      Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p) (1 * p)
        (w + 1)) 0 ⟨0, by omega⟩ ≠ 0) :
    ∀ Y, EnterOut (Prof.span P₁) w p D.LH Y → Y (Fin.last w) (Fin.last w) = 0 := by
  classical
  intro Y hY
  obtain ⟨hfc, cbM, hpE, hfreeP, hfreeM⟩ := cellSetting_facts K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing D.hH
  have hvar : ∀ k, 1 ≤ k → k ≤ Prof.span P₁ →
      ∃ Dk : DerL, IsVariation Dk (Prof.span P₁) jtSeries ((X : LambdaField⟦X⟧) ^ k) :=
    fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation (Prof.span P₁) k hk1 hkm
      exact ⟨Dk, hD⟩
  obtain ⟨hrowP, hrowM⟩ := mate_row0_vanish (d := 0) he hweak D.hH D.h0H D.hlastH heF hwF' D.hF
    D.h0F D.hlastF D.hχ D.hws D.hs1 D.cH1 D.cH2 D.cK1 D.cK2 D.cF1 D.cF2 D.cG1 D.cG2 D.cH0 D.cK0
    D.cF0 D.cG0 hvar hrS hrT
  have hBp := blk_projOp_head D.LH D.hws D.cH1 D.cH2
  have hBm := blk_projOp_head (antiT D.LH) D.hws D.cK1 D.cK2
  have hP0 : ∀ i : Fin (w + 1), 0 < (i : ℕ) →
      Operators.blk (projOp (Prof.span P₁) D.LH jtSeries) p p (w + 1) 0 i = 0 := fun i hi => by
    rw [hBp]; exact gauged_row0_zero _ _ _ 0 hrowP i hi
  have hM0 : ∀ i : Fin (w + 1), 0 < (i : ℕ) →
      Operators.blk (projOp (Prof.span P₁) (antiT D.LH) jtSeries) p p (w + 1) 0 i = 0 :=
    fun i hi => by
      rw [hBm]; exact gauged_row0_zero _ _ _ 0 hrowM i hi
  have hnsP : Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (1 * p) (1 * p)
      (w + 1) 0 (Fin.last w) = 0 := by
    rw [one_mul, ← hLH]; exact hP0 _ (by simp; omega)
  have hnsM : Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (1 * p)
      (1 * p) (w + 1) 0 (Fin.last w) = 0 := by
    rw [one_mul, ← hLH]; exact hM0 _ (by simp; omega)
  have hrzj : ∀ j, 1 ≤ j → j < j₀ → ∀ i : Fin (w + 1), 0 < (i : ℕ) →
      (Operators.blk (projOp (Prof.span P₁) (castBoard P₂ hspan) jtSeries) (j * p) (j * p) (w + 1) -
        Operators.blk (projOp (Prof.span P₁) (antiT (castBoard P₂ hspan)) jtSeries) (j * p) (j * p)
          (w + 1)) 0 i = 0 := by
    intro j hj1 hjk i hi
    rcases Nat.eq_or_lt_of_le hj1 with hj | hj
    · subst hj
      rw [Matrix.sub_apply, one_mul, ← hLH, hP0 i hi, hM0 i hi, sub_self]
    · exact hrzj2 j hj hjk i hi
  have hrun := lem_free_stop_at_spanning0_nw (c := w) (d := 0) K hS hχ hch hper hwid hM hspan hk2 hkM
    hsK hini hterm hcells hKwin hearlyP hearlyT hattain (by omega) hwpos hj₀ hj₀k hrzj hrd0
    hnsP hnsM hspanning
  have h := hrun
  rw [mulVec_mono _ (le_refl _)] at h
  rw [enterOut_eq_devOf D hY, hLH]
  exact h


end SkewRestorationClock.Cell
