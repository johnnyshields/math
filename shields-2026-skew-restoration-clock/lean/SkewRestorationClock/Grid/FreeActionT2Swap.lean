/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.ChartSourceWitnessT2
import SkewRestorationClock.Grid.FreeActionLocChart
import SkewRestorationClock.Grid.FreeActionA1Layout
import SkewRestorationClock.Grid.FreeActionHeightsT2

/-!
# The hypotheses of the chart theorem at a pair with `a = 1`, `t = 2`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1`).

The pair of `Grid/T2Pair` with the roles exchanged: the source is `t2Mate = pairMark ∘ t2OuterM`
(`p = 3`, `w = 2`, `M = 5`, span `17`), the mate is `t2Src = pairMark ∘ rotate t2OuterM`, whose only
large component `[6, 14]` has `t = 2` and opens at the grid index `2`, so the head `1` is free
(`t2Src_head1_free`).  `t2_swap_normalBorder_loc` and `t2_swap_a1_layout` instantiate
`normalBorder_loc_chart_source` and `a1_layout` at it, discharging every hypothesis: the chart, the
induction hypothesis `hIH`, the windows of the mark, the freeness of the head.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

/-- The chart of the exchanged source `t2Mate`. -/
def t2SwapChart : Chart := ⟨t2OuterM, pairMark⟩

theorem t2SwapChart_proper : t2SwapChart.IsProperLegal := by
  refine ⟨t2OuterM_connected, ?_, ?_, pairMark_legal⟩
  · have h : span t2OuterM ≤ t2OuterM.card := Finset.card_image_le
    have := t2OuterM_span
    change 2 ≤ t2OuterM.card
    omega
  · have h : span pairMark.E ≤ pairMark.E.card := Finset.card_image_le
    have := pairMark_span_E
    change 2 ≤ pairMark.E.card
    omega

theorem t2SwapChart_chartOf : t2SwapChart.IsChartOf t2Mate.cells := by
  obtain ⟨v, hv⟩ := t2Mate_hv
  exact ⟨-v, eq_translate_symm hv⟩

theorem t2SwapChart_facts : t2SwapChart.period = ((3 : ℕ) : ℤ) ∧ t2SwapChart.ω.width = 2 ∧
    span t2SwapChart.D = 5 :=
  ⟨pairMark_period, pairMark_width, t2OuterM_span⟩

theorem t2Src_hKwin : WindowsAgree 3 pairMark.E t2Src.cells := by
  obtain ⟨u, hu⟩ := exists_translate_of_normalize_eq
    (show normalize (firstWindow 3 pairMark.E) = normalize (firstWindow 3 t2Src.cells) by
      decide +kernel)
  obtain ⟨v, hv⟩ := exists_translate_of_normalize_eq
    (show normalize (lastWindowP 3 pairMark.E) = normalize (lastWindowP 3 t2Src.cells) by
      decide +kernel)
  exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩

/-- The induction hypothesis at the exchanged pair. -/
theorem t2Src_hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows t2Src, profCols t2Src) A B), 3 ≤ B - A →
    ∀ (S : Setting 3 2 (B - A) (compProfile h0).schur t2Mate t2Src) (k : ℕ), 1 ≤ k →
    k ≤ S.O₂.r → 3 + 2 < span (S.cellOf k) →
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = 3 ∧ χ'.ω.width = 2 ∧
      χ'.IsChartOf (S.cellOf k) := by
  intro A B h0 hl S k hk1 hk hbig
  obtain ⟨t, hst⟩ := exists_t_of_setting S hl (by norm_num : 2 < 3)
  have hcsp : span (S.cellOf k) = B - A := by
    rw [S.span_cellOf k hk, if_neg (by omega)]
  have ht2 : 2 ≤ t := by
    by_contra h
    have : t ≤ 1 := by omega
    have : t * 3 ≤ 1 * 3 := Nat.mul_le_mul_right 3 this
    omega
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  obtain ⟨v, hv⟩ := t2Src_hv
  obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ t2Src S.O₂ pairMark_legal pairMark_period
    (by norm_num) t2OuterS_connected (eq_translate_symm hv)
    (by rw [t2Src_span]; exact t2_largeHeights_src) (t := t) (by omega)
    (by rw [pairMark_width]; exact hst) hi
  refine ⟨⟨D, pairMark⟩, ⟨hD, ?_, ?_, pairMark_legal⟩, pairMark_period, pairMark_width, u, ?_⟩
  · have h : span D ≤ D.card := Finset.card_image_le
    change 2 ≤ D.card
    omega
  · have h : span pairMark.E ≤ pairMark.E.card := Finset.card_image_le
    have := pairMark_span_E
    change 2 ≤ pairMark.E.card
    omega
  · have : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
      simp only [Setting.cellOf, hi, dite_true]
    rw [this]
    exact hu

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

/-- **`normalBorder_loc_chart_source` at the exchanged T2 pair, head `1`.** -/
theorem t2_swap_normalBorder_loc :
    ∃ (S : Setting 3 2 (14 - 6) (compProfile t2Src_comp).schur t2Mate t2Src) (i : ℕ)
      (DL DR : Diagram), i ≤ S.O₁.r ∧ IsConnectedSkew DL ∧ IsConnectedSkew DR ∧
      ∃ (AK : Diagram) (t : ℕ), IsConnectedSkew AK ∧ 14 - 6 = t * 3 + 2 ∧ span AK = t ∧
      1 * 3 + 2 ≤ 14 - 6 ∧
      LocSeries (compProfile t2Src_comp).schur (1 * 3 + 2)
        (unitU (Prof.span t2Src) (Prof.properPaddedInverse t2Src) jtSeries) ∧
      LocSeries (compProfile t2Src_comp).schur (1 * 3 + 2) (diagU (pairMark.compose DL)) ∧
      LocSeries (compProfile t2Src_comp).schur (1 * 3 + 2)
        (diagU (pairMark.rotate.compose (rotate DR))) := by
  obtain ⟨S, i, DL, DR, hi, hDL, hDR, -, -, AK, t, hAK, hst, -, hspAK, -, -, -, -, -, hle, -, hP, -, hL, hR⟩ :=
    normalBorder_loc_chart_source (r := 7) (p := 3) (w := 2) (M := 5) (a := 1)
      (P₁ := t2Mate) (P₂ := t2Src) t2Schur t2SwapChart_proper t2SwapChart_chartOf
      t2SwapChart_facts.1 t2SwapChart_facts.2.1 t2SwapChart_facts.2.2 (A := 6) (B := 14)
      t2Src_comp (by norm_num) t2Src_hIH pairMark_legal pairMark_period pairMark_span_E t2Src_hKwin
      (Or.inl rfl) (fun a₀ l h => t2Src_head1_free a₀ l h)
  exact ⟨S, i, DL, DR, hi, hDL, hDR, AK, t, hAK, hst, hspAK, hle, hP, hL, hR⟩

/-- **`a1_layout` at the exchanged T2 pair.**  The cuts of the mate at `w + 1`, `M p`, `p` and
`p + w + 1` and the linear form of the prime. -/
theorem t2_swap_a1_layout :
    Prof.span t2Src = 5 * 3 + 2 ∧ 2 ≤ 5 ∧ IsCut (Prof.properPaddedInverse t2Src) (2 + 1) ∧
      IsCut (Prof.properPaddedInverse t2Src) (5 * 3) ∧
      IsCut (Prof.properPaddedInverse t2Src) (1 * 3) ∧
      IsCut (Prof.properPaddedInverse t2Src) (1 * 3 + (2 + 1)) ∧
      ∃ S : Setting 3 2 (14 - 6) (compProfile t2Src_comp).schur t2Mate t2Src, ∃ c r' : Lambda,
        (compProfile t2Src_comp).schur = c * MvPolynomial.X (14 - 6).toPNat' + r' ∧ c ≠ 0 ∧
          (14 - 6).toPNat' ∉ c.vars ∧ (14 - 6).toPNat' ∉ r'.vars ∧ 3 ≤ 14 - 6 ∧ 3 + 2 < 14 - 6 :=
  a1_layout (r := 7) (p := 3) (w := 2) (M := 5) (P₁ := t2Mate) (P₂ := t2Src) t2Schur
    t2SwapChart_proper t2SwapChart_chartOf t2SwapChart_facts.1 t2SwapChart_facts.2.1
    t2SwapChart_facts.2.2 (A := 6) (B := 14) t2Src_comp (by norm_num) (by norm_num) t2Src_hIH
    pairMark_legal pairMark_period pairMark_span_E t2Src_hKwin
    (fun a₀ l h => t2Src_head1_free a₀ l h)

end SkewRestorationClock.Grid
