-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoreChartAll.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoreChartAll.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoreChartAll.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CoreChartCasesB

/-!
# Core charts of an arbitrary chart, by mark type

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:marked-core`) for ordinary and mixed marks together.

A mixed positive mark always has distinct phases (`markKind_distinct_of_mixed`, from
`IsLegalNonempty.phases_lt`), so a mixed chart needs only the distinct-phase core chart:
`MixedCoreChart` names that statement.  With it, every core-chart pair used by the exits is
available for arbitrary marks.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **`lem:marked-core`, mixed marks.**  A proper legal chart with a mixed mark has a core chart of
the same period and width whose outer is the original one up to antitransposition. -/
def MixedCoreChart : Prop :=
  ∀ χ : Chart, χ.IsProperLegal → χ.ω.case.IsMixed →
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ SameFnUpToAT χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E)

theorem W_nonempty_of_mixed {χ : Chart} (hχ : χ.IsProperLegal) (hm : χ.ω.case.IsMixed) :
    χ.ω.W.Nonempty := by
  by_contra hcon
  have hl : χ.ω.IsLegalEmpty := ⟨hχ.2.2.2, Finset.not_nonempty_iff_eq_empty.mp hcon⟩
  have := hl.case_a
  rcases hm with h | h <;> rw [h] at this <;> exact absurd this (by decide)

/-- A positive mixed mark has distinct phases. -/
theorem markKind_distinct_of_mixed {χ : Chart} (hχ : χ.IsProperLegal)
    (hm : χ.ω.case.IsMixed) : markKind χ.ω = .distinct := by
  have hl : χ.ω.IsLegalNonempty := ⟨hχ.2.2.2, W_nonempty_of_mixed hχ hm⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hlt := hl.phases_lt hm hph
  obtain ⟨e1, e2⟩ := phase_eq hl hph
  have hwz : (χ.ω.width : ℤ) = χ.ω.widthZ := rfl
  have hw : χ.ω.width ≠ 0 := by have := hl.width_pos; omega
  have hne : phaseS χ.ω ≠ phaseT χ.ω := by rw [e1, e2]; omega
  unfold markKind
  simp [hw, hne]

theorem not_mixed_of_ne_distinct {χ : Chart} (hχ : χ.IsProperLegal)
    (hk : markKind χ.ω ≠ .distinct) : ¬ χ.ω.case.IsMixed :=
  fun hm => hk (markKind_distinct_of_mixed hχ hm)

/-- **Distinct phases, any mark.** -/
theorem core_chart_distinct_all (hM : MixedCoreChart) {χ : Chart} (hχ : χ.IsProperLegal)
    (hk : markKind χ.ω = .distinct) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ SameFnUpToAT χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  by_cases hm : χ.ω.case.IsMixed
  · exact hM χ hχ hm
  · exact core_chart_distinct_ord hχ hm hk

private theorem core_pair_of {R R' : Diagram → Diagram → Prop} {F H : Diagram} {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hs : cellSchur F = cellSchur H)
    (c1 : ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ R χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E))
    (c2 : ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ'.parent) ∧
      ψ.period = χ'.period ∧ ψ.ω.width = χ'.ω.width ∧ R' χ'.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ'.ω.E)) :
    CoreChartPairR2 R R' F H χ χ' := by
  have hFc := connected_of_isChartOf hχ hF
  have hHc := connected_of_isChartOf hχ' hH
  obtain ⟨sF, hsF⟩ := hF
  obtain ⟨sH, hsH⟩ := hH
  have e1 : coreDiagram F = coreDiagram χ.parent := by
    rw [hsF]; exact coreDiagram_translate (connected_of_chart_parent hχ) sF
  have e2 : coreDiagram H = coreDiagram χ'.parent := by
    rw [hsH]; exact coreDiagram_translate (connected_of_chart_parent hχ') sH
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := c1
  obtain ⟨ψ', h1', h2', h3', h4', h5', h6'⟩ := c2
  refine ⟨zeroFreeDiagram_coreDiagram hFc, zeroFreeDiagram_coreDiagram hHc,
    cellSchur_coreDiagram_eq hFc hHc hs, ψ, ψ', h1, h1', ?_, ?_, h3, h3', h4, h4', h5, h5',
    h6, h6'⟩
  · rw [e1]; exact h2
  · rw [e2]; exact h2'

theorem coreChartPair_distinct_all (hM : MixedCoreChart) {F H : Diagram} {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hk : markKind χ.ω = .distinct) (hk' : markKind χ'.ω = .distinct)
    (hs : cellSchur F = cellSchur H) : CoreChartPairDistinct F H χ χ' :=
  core_pair_of hχ hχ' hF hH hs (core_chart_distinct_all hM hχ hk)
    (core_chart_distinct_all hM hχ' hk')

theorem coreChartPair_distinct_collapse_all (hM : MixedCoreChart) {F H : Diagram}
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F)
    (hH : χ'.IsChartOf H) (hk : markKind χ.ω = .distinct) (hk' : markKind χ'.ω ≠ .distinct)
    (hs : cellSchur F = cellSchur H) :
    CoreChartPairR2 SameFnUpToAT CoreOuterCollapse F H χ χ' :=
  core_pair_of hχ hχ' hF hH hs (core_chart_distinct_all hM hχ hk)
    (core_chart_collapse_ord hχ' (not_mixed_of_ne_distinct hχ' hk') hk')

/-- **`CoreChartPair` for two arbitrary charts of Schur-equal parents.** -/
theorem coreChartPair_all (hM : MixedCoreChart) {F H : Diagram} {χ χ' : Chart}
    (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hs : cellSchur F = cellSchur H) : CoreChartPair F H χ χ' := by
  have one : ∀ {ρ : Chart}, ρ.IsProperLegal →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram ρ.parent) ∧
        ψ.period = ρ.period ∧ ψ.ω.width = ρ.ω.width ∧ CoreOuter ρ.D ψ.D ∧
        ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram ρ.ω.E) := by
    intro ρ hρ
    by_cases hm : ρ.ω.case.IsMixed
    · obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := hM ρ hρ hm
      exact ⟨ψ, h1, h2, h3, h4, Or.inl h5, h6⟩
    · exact core_chart_of_ordinary hρ hm
  exact core_pair_of hχ hχ' hF hH hs (one hχ) (one hχ')

end SkewRibbonPeriod
