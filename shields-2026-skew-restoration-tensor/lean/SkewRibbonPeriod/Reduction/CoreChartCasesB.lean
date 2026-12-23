-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoreChartCasesB.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoreChartCasesB.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoreChartCasesB.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoreChartCases
import SkewRibbonPeriod.Core.CoreChartB

/-!
# Core charts of an ordinary chart, by mark type

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:marked-core`): the case-(b) charts are read from the case-(a) charts by
antitransposition, `markKind` being unchanged.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem at_case_a {χ : Chart} (hb : χ.ω.case = .b) : χ.at.ω.case = .a := by
  change χ.ω.case.anti = .a; rw [hb]; rfl

theorem W_nonempty_of_case_b {χ : Chart} (hχ : χ.IsProperLegal) (hb : χ.ω.case = .b) :
    χ.ω.W.Nonempty := by
  by_contra hcon
  have hl : χ.ω.IsLegalEmpty := ⟨hχ.2.2.2, Finset.not_nonempty_iff_eq_empty.mp hcon⟩
  have := hl.case_a
  rw [hb] at this
  exact absurd this (by decide)

/-- **Distinct phases, ordinary marks.** -/
theorem core_chart_distinct_ord {χ : Chart} (hχ : χ.IsProperLegal) (hord : ¬ χ.ω.case.IsMixed)
    (hk : markKind χ.ω = .distinct) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ SameFnUpToAT χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  cases hc : χ.ω.case
  · exact core_chart_distinct hχ hc hk
  · have hW := W_nonempty_of_case_b hχ hc
    have hat := hχ.at hW
    have hk' : markKind χ.at.ω = .distinct := by
      change markKind χ.ω.anti = _; rw [markKind_anti]; exact hk
    obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_distinct hat (at_case_a hc) hk'
    have hP : IsConnectedSkew χ.parent := connected_of_chart_parent hχ
    have hpar : χ.at.parent = antitranspose χ.parent := Chart.at_parent hχ hord
    have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
    refine ⟨ψ, h1, ?_, ?_, ?_, h5, ?_⟩
    · rw [hpar, coreDiagram_antitranspose hP] at h2; exact h2
    · rw [h3]; exact Chart.at_period χ
    · rw [h4]; exact MarkedInner.width_anti χ.ω
    · obtain ⟨u, hu⟩ := h6
      refine ⟨u, ?_⟩
      rw [hu]
      change translate u (coreDiagram (antitranspose χ.ω.E)) = _
      rw [coreDiagram_antitranspose hE]
  · exact absurd (by simp [hc, AttachCase.IsMixed]) hord
  · exact absurd (by simp [hc, AttachCase.IsMixed]) hord

/-- **Coincident or empty mark, ordinary marks.** -/
theorem core_chart_collapse_ord {χ : Chart} (hχ : χ.IsProperLegal) (hord : ¬ χ.ω.case.IsMixed)
    (hk : markKind χ.ω ≠ .distinct) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ CoreOuterCollapse χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  cases hc : χ.ω.case
  · exact core_chart_collapse hχ hc hk
  · have hW := W_nonempty_of_case_b hχ hc
    have hat := hχ.at hW
    have hk' : markKind χ.at.ω ≠ .distinct := by
      change markKind χ.ω.anti ≠ _; rw [markKind_anti]; exact hk
    obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_collapse hat (at_case_a hc) hk'
    have hP : IsConnectedSkew χ.parent := connected_of_chart_parent hχ
    have hpar : χ.at.parent = antitranspose χ.parent := Chart.at_parent hχ hord
    have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
    refine ⟨ψ, h1, ?_, ?_, ?_, h5, ?_⟩
    · rw [hpar, coreDiagram_antitranspose hP] at h2; exact h2
    · rw [h3]; exact Chart.at_period χ
    · rw [h4]; exact MarkedInner.width_anti χ.ω
    · obtain ⟨u, hu⟩ := h6
      refine ⟨u, ?_⟩
      rw [hu]
      change translate u (coreDiagram (antitranspose χ.ω.E)) = _
      rw [coreDiagram_antitranspose hE]
  · exact absurd (by simp [hc, AttachCase.IsMixed]) hord
  · exact absurd (by simp [hc, AttachCase.IsMixed]) hord

theorem coreChartPair_distinct_ord {F H : Diagram} {χ χ' : Chart} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hord : ¬ χ.ω.case.IsMixed) (hord' : ¬ χ'.ω.case.IsMixed) (hk : markKind χ.ω = .distinct)
    (hk' : markKind χ'.ω = .distinct) (hs : cellSchur F = cellSchur H) :
    CoreChartPairDistinct F H χ χ' := by
  have hFc := connected_of_isChartOf hχ hF
  have hHc := connected_of_isChartOf hχ' hH
  obtain ⟨sF, hsF⟩ := hF
  obtain ⟨sH, hsH⟩ := hH
  have e1 : coreDiagram F = coreDiagram χ.parent := by
    rw [hsF]; exact coreDiagram_translate (connected_of_chart_parent hχ) sF
  have e2 : coreDiagram H = coreDiagram χ'.parent := by
    rw [hsH]; exact coreDiagram_translate (connected_of_chart_parent hχ') sH
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_distinct_ord hχ hord hk
  obtain ⟨ψ', h1', h2', h3', h4', h5', h6'⟩ := core_chart_distinct_ord hχ' hord' hk'
  refine ⟨zeroFreeDiagram_coreDiagram hFc, zeroFreeDiagram_coreDiagram hHc,
    cellSchur_coreDiagram_eq hFc hHc hs, ψ, ψ', h1, h1', ?_, ?_, h3, h3', h4, h4', h5, h5',
    h6, h6'⟩
  · rw [e1]; exact h2
  · rw [e2]; exact h2'

theorem coreChartPair_distinct_collapse_ord {F H : Diagram} {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hord : ¬ χ.ω.case.IsMixed) (hord' : ¬ χ'.ω.case.IsMixed) (hk : markKind χ.ω = .distinct)
    (hk' : markKind χ'.ω ≠ .distinct) (hs : cellSchur F = cellSchur H) :
    CoreChartPairR2 SameFnUpToAT CoreOuterCollapse F H χ χ' := by
  have hFc := connected_of_isChartOf hχ hF
  have hHc := connected_of_isChartOf hχ' hH
  obtain ⟨sF, hsF⟩ := hF
  obtain ⟨sH, hsH⟩ := hH
  have e1 : coreDiagram F = coreDiagram χ.parent := by
    rw [hsF]; exact coreDiagram_translate (connected_of_chart_parent hχ) sF
  have e2 : coreDiagram H = coreDiagram χ'.parent := by
    rw [hsH]; exact coreDiagram_translate (connected_of_chart_parent hχ') sH
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_distinct_ord hχ hord hk
  obtain ⟨ψ', h1', h2', h3', h4', h5', h6'⟩ := core_chart_collapse_ord hχ' hord' hk'
  refine ⟨zeroFreeDiagram_coreDiagram hFc, zeroFreeDiagram_coreDiagram hHc,
    cellSchur_coreDiagram_eq hFc hHc hs, ψ, ψ', h1, h1', ?_, ?_, h3, h3', h4, h4', h5, h5',
    h6, h6'⟩
  · rw [e1]; exact h2
  · rw [e2]; exact h2'

end SkewRibbonPeriod
