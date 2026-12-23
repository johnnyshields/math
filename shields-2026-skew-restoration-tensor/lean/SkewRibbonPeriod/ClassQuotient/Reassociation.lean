-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/ClassQuotient/Reassociation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/ClassQuotient/Reassociation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/ClassQuotient/Reassociation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Defs
import SkewRibbonPeriod.StrictArea

/-!
# Periods and widths through a reassociation

Supports `prop:class-quotient` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent
and actual realization" (`sec:descent`).

If the coarse mark `η` on `U = V ∘_ω E` is reassociated through a legal mark `μ` on `V`, the
reassociation identity holds for every connected outer, so comparing spans on a two-cell and a
three-cell row gives `q_η = q_ω q_μ` and `w_η = q_ω w_μ + w_ω`.

Rotation of a chart rotates its parent, so the rotated chart is a chart of the rotated diagram.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **Period and width of a reassociation.**  For a reassociation `η.compose C = ω.compose
(μ.compose (γ C))` valid for every connected `C`, the period of `η` is the product of the periods
of `ω` and `μ`, and the width of `η` is `q_ω w_μ + w_ω`. -/
theorem IsReassociation.period_width {ω η μ : MarkedInner} {V : Diagram} {γ : Diagram → Diagram}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hμ : μ.IsLegal)
    (h : MarkedInner.IsReassociation ω η V μ γ) :
    η.period = ω.period * μ.period ∧ (η.width : ℤ) = ω.period * μ.width + ω.width := by
  have spans : ∀ s e : ℤ, s < e →
      ((e - s).toNat : ℤ) * η.period + η.width =
        (((e - s).toNat : ℤ) * μ.period + μ.width) * ω.period + ω.width := by
    intro s e hse
    have hr : IsConnectedSkew (rowCells s e) := isConnectedSkew_rowCells hse
    have hγ : IsConnectedSkew (γ (rowCells s e)) := h.connected_gamma hr
    have hspanγ : span (γ (rowCells s e)) = span (rowCells s e) := by
      rcases h.gamma with h1 | ⟨h1, -⟩
      · rw [h1]; rfl
      · rw [h1]; exact span_antitranspose
    have e1 := MarkedInner.span_compose hr hη
    have e2 := MarkedInner.span_compose hγ hμ
    have e3 := MarkedInner.span_compose (hμ.isConnectedSkew_compose hγ) hω
    have hce := h.compose_eq _ hr
    rw [hce] at e1
    rw [hspanγ, span_rowCells] at e2
    rw [span_rowCells] at e1
    rw [e2] at e3
    rw [e3] at e1
    exact e1.symm
  have a2 := spans 0 2 (by norm_num)
  have a3 := spans 0 3 (by norm_num)
  simp only [sub_zero] at a2 a3
  norm_num at a2 a3
  constructor
  · nlinarith
  · nlinarith

namespace Chart

/-- A chart of `F` rotates to a chart of the rotated diagram. -/
theorem isChartOf_rotate {χ : Chart} (h : χ.IsProperLegal) {F : Diagram} (hF : χ.IsChartOf F) :
    χ.rotate.IsChartOf (SkewGluing.rotate F) := by
  obtain ⟨t, ht⟩ := hF
  refine ⟨-t, ?_⟩
  rw [ht, rotate_translate_eq, Chart.parent_rotate h]

end Chart

end SkewRibbonPeriod
