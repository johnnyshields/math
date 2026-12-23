-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreChartMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreChartMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreChartMixed.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreChartB
import SkewRibbonPeriod.Core.CoreMixedAny

/-!
# Core charts of a chart of any attachment case

Formalizes `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), in the form `CoreChartPair` consumes, for every attachment
case of the original mark.

* `core_chart_of_mixed`: a proper legal chart with a mixed mark has a core chart with the same
  period and width, native the core of the original native, and outer the original outer up to
  translation;
* `core_chart_of_any`: the same with outer `CoreOuter`, for any case;
* `coreChartPair_of_charts`: `CoreChartPair` for two proper legal charts of Schur-equal parents,
  with no hypothesis on the cases.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **Core charts of a chart with a mixed mark.** -/
theorem core_chart_of_mixed {χ : Chart} (hχ : χ.IsProperLegal) (hmix : χ.ω.case.IsMixed) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ SameFnUpToAT χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  have hw := TwoRoots.width_pos_of_mixed hχ hmix
  have hW : χ.ω.W.Nonempty := by
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    omega
  have hl : χ.ω.IsLegalNonempty := ⟨hχ.2.2.2, hW⟩
  have hD2 : 2 ≤ span χ.D := two_le_span_of_two_le_card hχ.1 hχ.2.1
  obtain ⟨ψ, h1, h2, h3, h4, h5, ⟨u, hu⟩⟩ := core_chart_mixed_any hl hχ.1 hD2 hmix
  exact ⟨ψ, h1, h2, h3, h4, Or.inl (by rw [hu, cellSchur_translate]), h5⟩

/-- **Core charts of a chart of any attachment case.** -/
theorem core_chart_of_any {χ : Chart} (hχ : χ.IsProperLegal) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ CoreOuter χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  by_cases hmix : χ.ω.case.IsMixed
  · obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_of_mixed hχ hmix
    exact ⟨ψ, h1, h2, h3, h4, Or.inl h5, h6⟩
  · exact core_chart_of_ordinary hχ hmix

/-- **`CoreChartPair` for two proper legal charts of Schur-equal parents**, of any attachment
cases. -/
theorem coreChartPair_of_charts {F H : Diagram} {χ χ' : Chart} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hFH : cellSchur F = cellSchur H) : CoreChartPair F H χ χ' := by
  have hFc := connected_of_isChartOf hχ hF
  have hHc := connected_of_isChartOf hχ' hH
  obtain ⟨sF, hsF⟩ := hF
  obtain ⟨sH, hsH⟩ := hH
  have e1 : coreDiagram F = coreDiagram χ.parent := by
    rw [hsF]; exact coreDiagram_translate (connected_of_chart_parent hχ) sF
  have e2 : coreDiagram H = coreDiagram χ'.parent := by
    rw [hsH]; exact coreDiagram_translate (connected_of_chart_parent hχ') sH
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_of_any hχ
  obtain ⟨ψ', h1', h2', h3', h4', h5', h6'⟩ := core_chart_of_any hχ'
  refine ⟨zeroFreeDiagram_coreDiagram hFc, zeroFreeDiagram_coreDiagram hHc,
    cellSchur_coreDiagram_eq hFc hHc hFH, ψ, ψ', h1, h1', ?_, ?_, h3, h3', h4, h4', h5, h5',
    h6, h6'⟩
  · rw [e1]; exact h2
  · rw [e2]; exact h2'

end SkewRibbonPeriod
