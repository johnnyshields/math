/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationTensor.LemCellProved
import SkewRestorationClock.Cell.CrossB20
import SkewRestorationClock.Probes.Q4Setting
import SkewRestorationClock.Grid.UpperCompositePair

/-!
# A witness instance for the hypotheses of `lem:cell`

The hypotheses of `LemCellMark` hold at the `p = 4`, `w = 2` pair `q4Src`, `q4Mate` of the clock
library: the source is `markP4W2 ∘ srcP4` with the nonribbon outer `srcP4 = (3,3)/(1)`, the mate
is `markP4W2 ∘ matP4`, and the only positive component of span at least `4` of the mate is
`[4, 10]`, a cell of span `6 = p + w` which is a translate of `markP4W2 ∘ cellD`.
`lemCellMark_q4` applies `lemCellMark_proved` there.

Sorry-free.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Words SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid SkewRestorationClock.Strip
  SkewRestorationClock.Probes

/-- The chart `markP4W2 ∘ srcP4` of the source of the `p = 4`, `w = 2` pair. -/
def q4SrcChart : Chart := ⟨srcP4, markP4W2⟩

/-- The common window of the pair: the composite of `markP4W2` with a single cell. -/
def q4Window : Diagram := markP4W2.compose cellD

/-- **The hypotheses of `LemCellMark` hold at the `p = 4`, `w = 2` pair**, with the source chart
`q4SrcChart` and the window `q4Window`. -/
theorem lemCellMark_hyps_q4 :
    q4Src.schur = q4Mate.schur ∧ q4SrcChart.IsProperLegal ∧ q4SrcChart.IsChartOf q4Src.cells ∧
      q4SrcChart.period = ((4 : ℕ) : ℤ) ∧ ¬ IsRibbon q4SrcChart.D ∧ 0 < q4SrcChart.ω.width ∧
      AllLargeAreCells q4Mate 4 q4SrcChart.ω.width ∧ IsConnectedSkew q4Window ∧
      span q4Window = 4 + q4SrcChart.ω.width ∧
      CommonCells q4Src q4Mate 4 q4SrcChart.ω.width q4Window := by
  have hw : q4SrcChart.ω.width = 2 := markP4W2_width
  obtain ⟨v, hv⟩ := q4Src_hv
  refine ⟨q4Schur, ⟨outers_connected.1, by decide +kernel, by decide +kernel, markP4W2_legal⟩,
    ⟨-v, eq_translate_symm hv⟩, markP4W2_period, ?_, by rw [hw]; norm_num, ?_,
    markP4W2_legal.isConnectedSkew_compose cellD_connected, ?_, ?_⟩
  · have h : ∃ k < span srcP4, heightB srcP4 k ≠ 1 := by decide +kernel
    obtain ⟨k, hk, hne⟩ := h
    exact not_isRibbon_of_height hk hne
  · intro A B h0 hl
    obtain ⟨rfl, rfl⟩ := q4_classify h0 hl
    rw [hw]
  · rw [hw, q4Window, span_compose_nat markP4W2_legal markP4W2_period cellD_connected, cellD_span,
      markP4W2_width]
  · intro A B h0 hl
    obtain ⟨rfl, rfl⟩ := q4_classify h0 hl
    rw [hw]
    obtain ⟨S, hi, -⟩ := q4_setting
    obtain ⟨hr, h1⟩ := q4_setting_facts S hi
    refine ⟨S, fun k hk1 hk2 => ?_⟩
    obtain rfl : k = 1 := by omega
    exact q4_chart S hr h1 0 (by norm_num)

/-- **`lem:cell` at the `p = 4`, `w = 2` pair**: the common window carries a legal mark of pitch
`4` and width `2`. -/
theorem lemCellMark_q4 : LegalMarkOn 4 2 q4Window := by
  obtain ⟨hS, hχ, hch, hp, hD, hpos, hcells, hK, hKs, hcc⟩ := lemCellMark_hyps_q4
  have hw : q4SrcChart.ω.width = 2 := markP4W2_width
  have := lemCellMark_proved hS hχ hch hp hD hpos hcells q4Window hK hKs hcc
  rwa [hw] at this

-- Kernel reduction of the concrete composite computes its endpoint supports.
set_option synthInstance.maxSize 16384 in
set_option synthInstance.maxHeartbeats 1600000 in
-- The same finite reduction establishes both private singleton heights.
set_option maxHeartbeats 4000000 in
/-- The private singleton heights and actual terminal-mask inclusion for the q4 cell. -/
theorem q4_cell_admission_data :
    heightB q4Window 2 = 1 ∧ heightB q4Window (4 - 1) = 1 ∧
      Cell.TerminalInInitial 4 2 q4Window := by
  refine ⟨?_, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;> decide +kernel

/-- The literal q4 cell receives its mark by the inclusion construction. -/
theorem q4_cell_mark_from_inclusion : LegalMarkOn 4 2 q4Window := by
  obtain ⟨hHw, hHp, hincl⟩ := q4_cell_admission_data
  have hK : IsConnectedSkew q4Window :=
    markP4W2_legal.isConnectedSkew_compose cellD_connected
  have hspan : span q4Window = 4 + 2 := by
    rw [q4Window, Strip.span_compose_nat markP4W2_legal markP4W2_period cellD_connected,
      cellD_span, markP4W2_width]
  exact legalMarkOn_of_admits (u := 0) (by
    simpa only [SkewGluing.translate_zero] using
      Cell.admitsLegalMark_of_inclusion hK (by omega) (by omega) hspan hHw hHp hincl)

/-- The first head of the q4 mate starts its cell, so the direct first-start proof admits the mark. -/
theorem q4_cell_mark_from_first_start : LegalMarkOn 4 2 q4Window := by
  obtain ⟨hS, hχ, hch, hp, _, _, hc, _, _, hcommon⟩ := lemCellMark_hyps_q4
  have hstart : LargeComp q4Mate 4 q4SrcChart.ω.width 1 1 := by
    rw [show q4SrcChart.ω.width = 2 from markP4W2_width]
    exact ⟨4, 10, q4Mate_comp, by norm_num, by norm_num, by norm_num⟩
  have h := CellAdmission.legal_mark_on_of_first_start ⟨hχ, hp⟩ hch hS hc q4Window
    hcommon (Or.inl ⟨1, hstart⟩)
  rwa [show q4SrcChart.ω.width = 2 from markP4W2_width] at h

open SkewRestorationClock.Cell in
/-- The b20 chart has two free first heads and receives the literal cell's mark by the direct
trace proof. -/
theorem b20_cell_mark_from_free_trace : LegalMarkOn 3 2 b20Cell.cells := by
  suffices h : LegalMarkOn 3 b20ChartP.ω.width b20Cell.cells by
    simpa only [b20ChartP_width'] using h
  have hw := b20ChartP_width'
  have hM := b20ChartP_span'
  have hS : b20Cell.schur = cellSchur b20ChartP.ω.E :=
    b20Cell_schur.trans cellSchur_pairMark_E.symm
  have hc : AllLargeAreCells b20Mate 3 b20ChartP.ω.width := by
    intro A B h hl
    have := b20Mate_cells_unique A B h hl
    rw [hw]
    omega
  have hl : ∃ a l, LargeComp b20Mate 3 b20ChartP.ω.width a l := by
    rw [hw]
    exact ⟨3, 1, 9, 14, b20Mate_comp, by norm_num, by norm_num, by norm_num⟩
  have happ {a l : ℕ} (h : LargeComp b20Mate 3 b20ChartP.ω.width a l) : a = 3 ∧ l = 1 := by
    obtain ⟨B, C, hcomp, hlarge, hB, hC⟩ := h
    rw [hw] at hC
    have hlen := b20Mate_cells_unique B C hcomp hlarge
    have hp : IsPosComp (profRows b20Mate, profCols b20Mate) B (B + 5) := by
      rwa [show B + 5 = C by omega]
    have hs := b20Mate_span5 B hp
    omega
  have hf : ¬ ((∃ l, LargeComp b20Mate 3 b20ChartP.ω.width 1 l) ∨
      ∃ a l, LargeComp b20Mate 3 b20ChartP.ω.width a l ∧ a + l = span b20ChartP.D - 1) := by
    rintro (⟨l, hl'⟩ | ⟨a, l, hl', he⟩)
    · have h := (happ hl').1
      omega
    · rw [hM, (happ hl').1, (happ hl').2] at he
      omega
  exact cell_mark_of_two_free_firsts b20Cell b20ChartP_proper b20Partner_chartOf b20Schur.symm
    (by rw [hw]; norm_num) (by rw [hw, b20Cell_span]) b20Cell_windowsAgree hS hc hl hf

end SkewRestorationTensor
