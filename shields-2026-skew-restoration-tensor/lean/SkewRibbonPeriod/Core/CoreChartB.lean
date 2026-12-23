-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreChartB.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreChartB.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreChartB.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoreChartCases
import SkewRibbonPeriod.Reduction.CoreInterface
import SkewRibbonPeriod.Core.CoreSchur

/-!
# Core charts of a case-(b) chart, by antitransposition

Formalizes `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), for a mark of case (b).

Antitransposition exchanges the two boundary words as `(A, B) ↦ (1 - B, 1 - A)`, which leaves the
core words `((A - B)_+, (B - A)_+)` unchanged, so `coreDiagram (AT X) = coreDiagram X`
(`coreDiagram_antitranspose`).  A case-(b) chart is the antitransposition of a case-(a) chart with
the same outer, hence `core_chart_of_b`, and `core_chart_of_ordinary` for either ordinary case.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem coreDiagram_antitranspose {S : Diagram} (hS : IsConnectedSkew S) :
    coreDiagram (antitranspose S) = coreDiagram S := by
  have hsp : span (antitranspose S) = span S := span_antitranspose
  have hA : ∀ k : ℕ, 1 ≤ k → k < span S → coreA (antitranspose S) k = coreA S k := by
    intro k h1 h2
    have a := ordFold_wordA_antitranspose hS (k := (k : ℤ)) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
    have b := ordFold_wordB_antitranspose hS (k := (k : ℤ)) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
    unfold coreA
    rw [a, b]
    congr 1
    ring
  have hB : ∀ k : ℕ, 1 ≤ k → k < span S → coreB (antitranspose S) k = coreB S k := by
    intro k h1 h2
    have a := ordFold_wordA_antitranspose hS (k := (k : ℤ)) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
    have b := ordFold_wordB_antitranspose hS (k := (k : ℤ)) (by exact_mod_cast h1)
      (by exact_mod_cast h2)
    unfold coreB
    rw [a, b]
    congr 1
    ring
  unfold coreDiagram
  rw [hsp]
  exact FoldSupplied.fromBits_congr (fun k h1 h2 => hA k h1 h2) (fun k h1 h2 => hB k h1 h2)

/-- **Core charts of a case-(b) chart, by mark type.** -/
theorem core_chart_of_b {χ : Chart} (hχ : χ.IsProperLegal) (hcb : χ.ω.case = .b) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ CoreOuter χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  have hord : ¬ χ.ω.case.IsMixed := by simp [hcb, AttachCase.IsMixed]
  have hW : χ.ω.W.Nonempty := by
    by_contra hcon
    have hl : χ.ω.IsLegalEmpty := ⟨hχ.2.2.2, Finset.not_nonempty_iff_eq_empty.mp hcon⟩
    have := hl.case_a
    rw [hcb] at this
    exact absurd this (by decide)
  have hat := hχ.at hW
  have hcaa : χ.at.ω.case = .a := by
    change χ.ω.case.anti = .a
    rw [hcb]; rfl
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_of_a hat hcaa
  have hP : IsConnectedSkew χ.parent := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have hpar : χ.at.parent = antitranspose χ.parent := Chart.at_parent hχ hord
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  refine ⟨ψ, h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpar, coreDiagram_antitranspose hP] at h2; exact h2
  · rw [h3]; exact Chart.at_period χ
  · rw [h4]
    change χ.ω.anti.width = _
    exact MarkedInner.width_anti χ.ω
  · exact h5
  · obtain ⟨u, hu⟩ := h6
    refine ⟨u, ?_⟩
    rw [hu]
    change translate u (coreDiagram (antitranspose χ.ω.E)) = _
    rw [coreDiagram_antitranspose hE]

/-- **Core charts of an ordinary chart.** -/
theorem core_chart_of_ordinary {χ : Chart} (hχ : χ.IsProperLegal) (hord : ¬ χ.ω.case.IsMixed) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ CoreOuter χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  cases hc : χ.ω.case
  · exact core_chart_of_a hχ hc
  · exact core_chart_of_b hχ hc
  · exact absurd (by simp [hc, AttachCase.IsMixed]) hord
  · exact absurd (by simp [hc, AttachCase.IsMixed]) hord

/-- **`CoreChartPair` for two ordinary charts of Schur-equal parents.** -/
theorem coreChartPair_of_ordinary {F H : Diagram} {χ χ' : Chart} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hord : ¬ χ.ω.case.IsMixed) (hord' : ¬ χ'.ω.case.IsMixed)
    (hFH : cellSchur F = cellSchur H) : CoreChartPair F H χ χ' := by
  have hFc := connected_of_isChartOf hχ hF
  have hHc := connected_of_isChartOf hχ' hH
  obtain ⟨sF, hsF⟩ := hF
  obtain ⟨sH, hsH⟩ := hH
  have e1 : coreDiagram F = coreDiagram χ.parent := by
    rw [hsF]; exact coreDiagram_translate (connected_of_chart_parent hχ) sF
  have e2 : coreDiagram H = coreDiagram χ'.parent := by
    rw [hsH]; exact coreDiagram_translate (connected_of_chart_parent hχ') sH
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_of_ordinary hχ hord
  obtain ⟨ψ', h1', h2', h3', h4', h5', h6'⟩ := core_chart_of_ordinary hχ' hord'
  refine ⟨zeroFreeDiagram_coreDiagram hFc, zeroFreeDiagram_coreDiagram hHc,
    cellSchur_coreDiagram_eq hFc hHc hFH, ψ, ψ', h1, h1', ?_, ?_, h3, h3', h4, h4', h5, h5',
    h6, h6'⟩
  · rw [e1]; exact h2
  · rw [e2]; exact h2'

theorem markKind_anti (ω : MarkedInner) : markKind ω.anti = markKind ω := by
  unfold markKind phaseS phaseT
  rw [MarkedInner.width_anti, MarkedInner.middle_anti, minContent_antitranspose,
    maxContent_antitranspose, MarkedInner.anti_E, minContent_antitranspose,
    MarkedInner.period_anti]

/-- **Distinct phases, case (b).** -/
theorem core_chart_distinct_b {χ : Chart} (hχ : χ.IsProperLegal) (hcb : χ.ω.case = .b)
    (hk : markKind χ.ω = .distinct) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ SameFnUpToAT χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  have hord : ¬ χ.ω.case.IsMixed := by simp [hcb, AttachCase.IsMixed]
  have hW : χ.ω.W.Nonempty := by
    by_contra hcon
    have hl : χ.ω.IsLegalEmpty := ⟨hχ.2.2.2, Finset.not_nonempty_iff_eq_empty.mp hcon⟩
    have := hl.case_a
    rw [hcb] at this
    exact absurd this (by decide)
  have hat := hχ.at hW
  have hcaa : χ.at.ω.case = .a := by
    change χ.ω.case.anti = .a
    rw [hcb]; rfl
  have hkat : markKind χ.at.ω = .distinct := by
    change markKind χ.ω.anti = _
    rw [markKind_anti]; exact hk
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_distinct hat hcaa hkat
  have hP : IsConnectedSkew χ.parent := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have hpar : χ.at.parent = antitranspose χ.parent := Chart.at_parent hχ hord
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  refine ⟨ψ, h1, ?_, ?_, ?_, h5, ?_⟩
  · rw [hpar, coreDiagram_antitranspose hP] at h2; exact h2
  · rw [h3]; exact Chart.at_period χ
  · rw [h4]
    change χ.ω.anti.width = _
    exact MarkedInner.width_anti χ.ω
  · obtain ⟨u, hu⟩ := h6
    refine ⟨u, ?_⟩
    rw [hu]
    change translate u (coreDiagram (antitranspose χ.ω.E)) = _
    rw [coreDiagram_antitranspose hE]

/-- **Coincident or empty mark, case (b).** -/
theorem core_chart_collapse_b {χ : Chart} (hχ : χ.IsProperLegal) (hcb : χ.ω.case = .b)
    (hk : markKind χ.ω ≠ .distinct) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ CoreOuterCollapse χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  have hord : ¬ χ.ω.case.IsMixed := by simp [hcb, AttachCase.IsMixed]
  have hW : χ.ω.W.Nonempty := by
    by_contra hcon
    have hl : χ.ω.IsLegalEmpty := ⟨hχ.2.2.2, Finset.not_nonempty_iff_eq_empty.mp hcon⟩
    have := hl.case_a
    rw [hcb] at this
    exact absurd this (by decide)
  have hat := hχ.at hW
  have hcaa : χ.at.ω.case = .a := by
    change χ.ω.case.anti = .a
    rw [hcb]; rfl
  have hkat : markKind χ.at.ω ≠ .distinct := by
    change markKind χ.ω.anti ≠ _
    rw [markKind_anti]; exact hk
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_collapse hat hcaa hkat
  have hP : IsConnectedSkew χ.parent := hχ.2.2.2.isConnectedSkew_compose hχ.1
  have hpar : χ.at.parent = antitranspose χ.parent := Chart.at_parent hχ hord
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  refine ⟨ψ, h1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hpar, coreDiagram_antitranspose hP] at h2; exact h2
  · rw [h3]; exact Chart.at_period χ
  · rw [h4]
    change χ.ω.anti.width = _
    exact MarkedInner.width_anti χ.ω
  · unfold CoreOuterCollapse at h5 ⊢
    exact h5
  · obtain ⟨u, hu⟩ := h6
    refine ⟨u, ?_⟩
    rw [hu]
    change translate u (coreDiagram (antitranspose χ.ω.E)) = _
    rw [coreDiagram_antitranspose hE]

end SkewRibbonPeriod
