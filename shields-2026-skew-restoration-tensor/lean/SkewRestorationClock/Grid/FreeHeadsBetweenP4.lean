/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeHeadsBetweenP4.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeHeadsBetweenChart
import SkewRestorationClock.Grid.UpperWitnessP4
import SkewRestorationClock.Grid.UpperCompositePair
import SkewRestorationClock.Probes.P4FlipSource
import SkewRestorationClock.Cell.P4Final

/-!
# `FirstHeadBetween` at the free first head of the flipped `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` (free heads) at the chart source
`p4Mark' ∘ p4OuterM` of `p4Mate` with the mate `p4Src` (large component `[8, 13]`, heads `2`, `3` covered, head `1`
free).  The cuts of the head come from `firstHeadBetween_free_chart_source`; the initial inclusion is a finite
check and `eq:free-first` is `Cell.p4_hfree`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell PowerSeries

/-- The chart `⟨p4OuterM, p4Mark'⟩` of `p4Mate`. -/
def p4FlipChart : Chart := ⟨p4OuterM, p4Mark'⟩

theorem p4FlipChart_data :
    2 ≤ p4OuterM.card ∧ span p4OuterM = 4 ∧ (∃ k < span p4OuterM, heightB p4OuterM k ≠ 1) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  decide +kernel

theorem p4FlipChart_properLegal : IsProperLegalOfPitch p4FlipChart 4 := by
  obtain ⟨h2, -, -⟩ := p4FlipChart_data
  obtain ⟨-, -, hE, -⟩ := p4_outerS_data
  exact ⟨⟨p4OuterM_connected, h2, hE, p4Mark'_legal⟩, p4Mark'_period⟩

theorem p4FlipChart_isChartOf : p4FlipChart.IsChartOf p4Mate.cells :=
  ⟨0, by rw [translate_zero]; exact p4Mate_cells⟩

theorem p4FlipChart_not_ribbon : ¬ IsRibbon p4FlipChart.D := by
  obtain ⟨-, -, k, hk, hne⟩ := p4FlipChart_data
  exact not_isRibbon_of_height hk hne

/-- The induction hypothesis at the flipped pair: the only large component of `p4Src` has span `p + w`. -/
theorem p4Flip_hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows p4Src, profCols p4Src) A B), 4 ≤ B - A →
    ∀ (S : Setting 4 1 (B - A) (compProfile h0).schur p4Mate p4Src) (k : ℕ), 1 ≤ k →
    k ≤ S.O₂.r → 4 + 1 < span (S.cellOf k) →
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = 4 ∧ χ'.ω.width = 1 ∧
      χ'.IsChartOf (S.cellOf k) := by
  intro A B h0 hl S k hk1 hk hbig
  obtain ⟨rfl, rfl⟩ := pf_classify h0 hl
  have hcsp : span (S.cellOf k) = 13 - 8 := by
    rw [S.span_cellOf k hk, if_neg (by omega)]
  omega

theorem p4Flip_hKwin : WindowsAgree 4 p4Mark'.E p4Src.cells :=
  windowsAgree_mark_of_composite (v := 0) p4Mark'_legal p4_outerS_data.1 p4Mark'_period
    (by rw [translate_zero]; exact p4Src_cells)

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

/-- **The initial inclusion at the first internal head of `p4Src`.** -/
theorem p4Src_incl_first :
    Incl 1 4 (by rw [p4Src_span]; norm_num) (by rw [p4Src_span]; norm_num)
      (Finset.univ.image (Prof.properCol p4Src))
      (Finset.univ.image (Prof.properRow p4Src)) := by
  unfold Incl winSel
  decide +kernel

/-- **`FirstHeadBetween` at the free first head of the flipped pair, from the calibration.** -/
theorem p4Flip_firstHeadBetween (hw0 : 0 + (1 + 1) ≤ Prof.span p4Src + 1)
    (hws : 1 * 4 + (1 + 1) ≤ Prof.span p4Src + 1) (hbm : 4 * 4 + 1 = Prof.span p4Src) :
    FirstHeadBetween (Finset.univ.image (Prof.properCol p4Src))
      (Finset.univ.image (Prof.properRow p4Src)) (1 * 4) (4 * 4) 1 hbm hw0 hws := by
  obtain ⟨-, hspD, -⟩ := p4FlipChart_data
  have hS : p4Mate.schur = p4Src.schur := p4Schur.symm
  refine firstHeadBetween_free_chart_source (r := 10) (P₁ := p4Mate) (P₂ := p4Src) hS
    p4FlipChart_properLegal.1 p4FlipChart_isChartOf p4Mark'_period p4Mark'_width hspD
    ⟨8, 13, p4Src_comp, by norm_num⟩ p4Flip_hIH p4Mark'_legal p4Mark'_period p4Mark'_span_E
    p4Flip_hKwin (by norm_num) ?_ hbm hw0 hws ?_ ?_
  · rintro ⟨a, l, ⟨A, B, h0, hl, hA, hB⟩, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := pf_classify h0 hl
    omega
  · simpa using p4Src_incl_first
  · intro x hx
    have := p4_hfree x hx
    simpa [p4Src_span] using this

end SkewRestorationClock.Grid
