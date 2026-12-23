/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/UpperWitnessP4.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.UpperChartSource
import SkewRestorationClock.Probes.LayoutTInstance
import SkewRestorationClock.Probes.P4Setting

/-!
# The upper triangles of `lem:private-return` at the `p = 4`, `w = 1` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof) at the chart source `p4Mark' ∘ p4OuterS` of `p4Src` and its mate
`p4Mate` (`p = 4`, `w = 1`, `M = 4`, large component `[4, 9]`).  The outer `p4OuterS` is not a ribbon,
`w + 2 = 3 <= 4 = p`, and the blocks have size `p - w - 2 + 1 = 2`, so the conclusion of
`upper_chart_source` is not vacuous.

`p4_hIH`: the induction hypothesis holds because the only large component is `[4, 9]`, of span
`p + w = 5`, so no cell of a setting is longer than `p + w`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Cell

/-- The first and last windows of the mark agree with those of the mate. -/
theorem p4_hKwin : WindowsAgree 4 p4Mark'.E p4Mate.cells := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := windowsAgree_composite_inner (ω := p4Mark') (p := 4)
    p4Mark'_legal p4OuterM_connected p4Mark'_period (u := 0) (Y := p4Mate.cells)
    (by rw [translate_zero]; exact p4Mate_cells)
  exact ⟨⟨-u, eq_translate_symm hu⟩, ⟨-v, eq_translate_symm hv⟩⟩

theorem p4Mark'_span_E : span p4Mark'.E = 4 + 1 := by
  have h : (span p4Mark'.E : ℤ) = p4Mark'.period + p4Mark'.width := p4Mark'_legal.1.span_eq
  rw [p4Mark'_period, p4Mark'_width] at h
  exact_mod_cast h

/-- The induction hypothesis at the pair: the only large component is `[4, 9]`, of span `p + w`. -/
theorem p4_hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows p4Mate, profCols p4Mate) A B), 4 ≤ B - A →
    ∀ (S : Setting 4 1 (B - A) (compProfile h0).schur p4Src p4Mate) (k : ℕ), 1 ≤ k →
    k ≤ S.O₂.r → 4 + 1 < span (S.cellOf k) →
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = 4 ∧ χ'.ω.width = 1 ∧
      χ'.IsChartOf (S.cellOf k) := by
  intro A B h0 hl S k hk1 hk hbig
  obtain ⟨rfl, rfl⟩ := p4_classify h0 hl
  have hcsp : span (S.cellOf k) = 9 - 4 := by
    rw [S.span_cellOf k hk, if_neg (by omega)]
  omega

/-- **The upper triangles of the changes of the principal blocks of the mate `p4Mate` between consecutive
private windows**, both readings, from the chain telescoping. -/
theorem p4_upper_chart_source :
    (∀ i < 4 - 1, ∀ x y : Fin (4 - 1 - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries)
          ((1 + 1) + (i + 1) * 4) ((1 + 1) + (i + 1) * 4) (4 - 1 - 2 + 1) -
        blk (projOp (Prof.span p4Mate) (Prof.properPaddedInverse p4Mate) jtSeries)
          ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1)) x y = 0) ∧
    (∀ i < 4 - 1, ∀ x y : Fin (4 - 1 - 2 + 1), x ≤ y →
      (blk (projOp (Prof.span p4Mate) (antiT (Prof.properPaddedInverse p4Mate)) jtSeries)
          ((1 + 1) + (i + 1) * 4) ((1 + 1) + (i + 1) * 4) (4 - 1 - 2 + 1) -
        blk (projOp (Prof.span p4Mate) (antiT (Prof.properPaddedInverse p4Mate)) jtSeries)
          ((1 + 1) + i * 4) ((1 + 1) + i * 4) (4 - 1 - 2 + 1)) x y = 0) := by
  obtain ⟨hχ, hper⟩ := p4Chart_properLegal
  obtain ⟨-, -, -, hspD, -⟩ := p4_outerS_data
  exact upper_chart_source (r := 10) (P₁ := p4Src) (P₂ := p4Mate) p4Schur hχ p4Chart_isChartOf
    hper p4Mark'_width hspD (by norm_num) p4Chart_not_ribbon ⟨4, 9, p4Mate_comp, by norm_num⟩
    p4_hIH p4Mark'_legal p4Mark'_period p4Mark'_span_E p4_hKwin

end SkewRestorationClock.Grid
