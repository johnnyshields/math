/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstChartClosed.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.SourceHeadSumsAssembly

/-!
# `eq:free-first` at a chart source with no input beyond the setting

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).  `freeFirst_chart_source_closed` is
`freeFirst_chart_source_paired` with `SourceHeadSums` supplied by `sourceHeadSums_of_chart_source`;
`freeFirst_chart_source_turn_closed` is the minus read (the plus read of the half-turn).  The
hypotheses are the proper legal chart of the source, the heights `H_D(1) = H_D(M' - 1) = 1`, a
`Setting` of the cell prime with `s = p + w`, and that the first internal head of the mate is not
covered.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words Matrix PowerSeries

/-- **`eq:free-first` at a chart source, the plus read.** -/
theorem freeFirst_chart_source_closed {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1)
    (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l) :
    ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p (w + 1) *ᵥ
        x =
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x :=
  freeFirst_chart_source_paired hS hχ hch hper hwid hM hM1 hw hh1 hh St hs hfree
    (sourceHeadSums_of_chart_source hS hχ hch hper hwid hM hM1 hw hh1 hh St hs)

/-- **`eq:free-first` at a chart source, the minus read.** -/
theorem freeFirst_chart_source_turn_closed {r p w M' s : ℕ} {f : Lambda}
    {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1)
    (St : Setting p w s f P₁.rotate P₂.rotate) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l) :
    ∀ x, rhoRow w (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
        jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          p p (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) *ᵥ x := by
  have hD : IsConnectedSkew χ.D := hχ.1
  have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hspD : span (SkewGluing.rotate χ.D) = M' + 1 := by rw [span_rotate]; exact hM
  refine freeFirst_chart_source_closed (χ := χ.rotate) (M' := M')
    (by rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS) hχ.rotate hch' hper
    ((MarkedInner.width_rotate χ.ω).trans hwid) hspD hM1 hw ?_ ?_ St hs hfree
  · show heightB (SkewGluing.rotate χ.D) 1 = 1
    rw [heightB_rotate_eq hD (by omega), hM, show M' + 1 - 1 - 1 = M' - 1 by omega]
    exact hh
  · show heightB (SkewGluing.rotate χ.D) (M' - 1) = 1
    rw [heightB_rotate_eq hD (by omega), hM, show M' + 1 - 1 - (M' - 1) = 1 by omega]
    exact hh1

end SkewRestorationClock.Cell
