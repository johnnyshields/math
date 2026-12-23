-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CoreChartCases.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CoreChartCases.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CoreChartCases.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonClassification
import SkewRibbonPeriod.Core.CoreChartAny
import SkewRibbonPeriod.Core.CoreCoinFull
import SkewRibbonPeriod.Core.CoreEmptyFull
import SkewRibbonPeriod.Core.CoreZeroFree
import SkewRibbonPeriod.Core.CoreSchur

/-!
# Core charts of an original case-(a) chart, by mark type

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:marked-core`) in the form `CoreChartPair` consumes.

`coreDiagram_translate`: the zero-free core is unchanged by translating the diagram.
`core_chart_of_a`: for a proper legal chart `χ` whose mark has case (a), the core of its parent has
a proper legal chart of the same period and width, whose native is the core of the original native
and whose outer is `CoreOuter` of the original outer.  The three mark types (empty, positive
coincident, positive distinct) are the lemmas of the core-chart development.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem coreDiagram_translate {S : Diagram} (hS : IsConnectedSkew S) (t : ℤ × ℤ) :
    coreDiagram (translate t S) = coreDiagram S := by
  have hsp : span (translate t S) = span S := span_translate t
  have hA : ∀ k : ℕ, 1 ≤ k → k < span S → coreA (translate t S) k = coreA S k := by
    intro k h1 h2
    have a := wordA_translate hS t (k := (k : ℤ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
    have b := wordB_translate hS t (k := (k : ℤ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
    unfold coreA; rw [a, b]
  have hB : ∀ k : ℕ, 1 ≤ k → k < span S → coreB (translate t S) k = coreB S k := by
    intro k h1 h2
    have a := wordA_translate hS t (k := (k : ℤ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
    have b := wordB_translate hS t (k := (k : ℤ)) (by exact_mod_cast h1) (by exact_mod_cast h2)
    unfold coreB; rw [a, b]
  unfold coreDiagram
  rw [hsp]
  have hlo : ∀ k : ℕ, k < span S →
      bitsLo (coreA (translate t S)) k = bitsLo (coreA S) k := by
    intro k hk
    unfold bitsLo
    rw [Finset.sum_congr rfl (fun m hm => hA (m + 1) (by omega)
      (by rw [Finset.mem_range] at hm; omega))]
  have hh : ∀ k : ℕ, k < span S →
      heightWord (coreA (translate t S)) (coreB (translate t S)) k =
        heightWord (coreA S) (coreB S) k := by
    intro k hk
    unfold heightWord
    rw [Finset.sum_congr rfl (fun m hm => by
      have hm' : m < k := Finset.mem_range.mp hm
      rw [hA (m + 1) (by omega) (by omega), hB (m + 1) (by omega) (by omega)])]
  unfold fromBits
  apply Finset.biUnion_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  rw [hlo k hk, hh k hk]

/-- **Core charts of a case-(a) chart, by mark type.** -/
theorem core_chart_of_a {χ : Chart} (hχ : χ.IsProperLegal) (hca : χ.ω.case = .a) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ CoreOuter χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  obtain ⟨hD, hDc, hEc, hω⟩ := hχ
  have hD2 : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hDc
  by_cases hW : χ.ω.W = ∅
  · have hl : χ.ω.IsLegalEmpty := ⟨hω, hW⟩
    obtain ⟨ψ, h1, h2, h3, h4, h5, ⟨u, hu⟩⟩ := core_chart_empty_full hl hEc hD hD2
    refine ⟨ψ, h1, h2, h3, ?_, Or.inr ?_, h5⟩
    · have a : ψ.ω.width = 0 := by simp [width, span, contents, h4]
      have b : χ.ω.width = 0 := by simp [width, span, contents, hW]
      rw [a, b]
    · rw [hu, cellSchur_translate]
  · have hl : χ.ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.mpr hW⟩
    obtain ⟨s, t, hph⟩ := hl.exists_phases
    by_cases hst : s = t
    · obtain ⟨ψ, h1, h2, h3, -, -, h6, h7, ⟨u, hu⟩⟩ :=
        core_chart_coin_full hl hD hD2 hca hph hst
      refine ⟨ψ, h1, h2, h3, h6, Or.inr ?_, h7⟩
      · rw [hu, cellSchur_translate]
    · obtain ⟨ψ, h1, h2, h3, -, h6, h7, ⟨u, hu⟩⟩ := core_chart_a_any hl hD hD2 hca hph hst
      refine ⟨ψ, h1, h2, h3, h6, Or.inl ?_, h7⟩
      rcases hu with hu | hu
      · exact Or.inl (by rw [hu, cellSchur_translate])
      · exact Or.inr (by rw [hu, cellSchur_translate, cellSchur_antitranspose])

/-- **`CoreChartPair` for two case-(a) charts** of Schur-equal parents. -/
theorem coreChartPair_of_a {F H : Diagram} {χ χ' : Chart} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hca : χ.ω.case = .a) (hca' : χ'.ω.case = .a)
    (hs : cellSchur F = cellSchur H) : CoreChartPair F H χ χ' := by
  have hFc := connected_of_isChartOf hχ hF
  have hHc := connected_of_isChartOf hχ' hH
  obtain ⟨sF, hsF⟩ := hF
  obtain ⟨sH, hsH⟩ := hH
  have e1 : coreDiagram F = coreDiagram χ.parent := by
    rw [hsF]; exact coreDiagram_translate (connected_of_chart_parent hχ) sF
  have e2 : coreDiagram H = coreDiagram χ'.parent := by
    rw [hsH]; exact coreDiagram_translate (connected_of_chart_parent hχ') sH
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_of_a hχ hca
  obtain ⟨ψ', h1', h2', h3', h4', h5', h6'⟩ := core_chart_of_a hχ' hca'
  refine ⟨zeroFreeDiagram_coreDiagram hFc, zeroFreeDiagram_coreDiagram hHc,
    cellSchur_coreDiagram_eq hFc hHc hs,
    ψ, ψ', h1, h1', ?_, ?_, h3, h3', h4, h4', h5, h5', h6, h6'⟩
  · rw [e1]; exact h2
  · rw [e2]; exact h2'

theorem phase_eq {ω : MarkedInner} (h : ω.IsLegalNonempty) {s t : ℤ} (hph : ω.IsPhases s t) :
    phaseS ω = s ∧ phaseT ω = t := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hmid := h.contents_middle hph
  have hS : minContent ω.middle = minContent ω.E + s := by
    apply minContent_eq_of
    · rw [hmid]; exact Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    · intro j hj; rw [hmid, Finset.mem_Icc] at hj; exact hj.1
  have hT : maxContent ω.middle = minContent ω.E + ω.period + t - 1 := by
    apply maxContent_eq_of
    · rw [hmid]; exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
    · intro j hj; rw [hmid, Finset.mem_Icc] at hj; exact hj.2
  unfold phaseS phaseT
  rw [hS, hT]
  constructor <;> omega

/-- The outer relation of a collapsed (coincident or empty) mark. -/
def CoreOuterCollapse (D D' : Diagram) : Prop := cellSchur D' = cellSchur (coreDiagram D)

/-- **Distinct phases.** -/
theorem core_chart_distinct {χ : Chart} (hχ : χ.IsProperLegal) (hca : χ.ω.case = .a)
    (hk : markKind χ.ω = .distinct) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ SameFnUpToAT χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  obtain ⟨hD, hDc, hEc, hω⟩ := hχ
  have hD2 : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hDc
  have hW : χ.ω.W ≠ ∅ := by
    intro hW
    have : χ.ω.width = 0 := by simp [width, span, contents, hW]
    unfold markKind at hk
    rw [if_pos this] at hk
    cases hk
  have hl : χ.ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.mpr hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨hS, hT⟩ := phase_eq hl hph
  have hst : s ≠ t := by
    intro hst
    have hwne : χ.ω.width ≠ 0 := by
      have := hl.width_pos
      have : (χ.ω.width : ℤ) = χ.ω.widthZ := rfl
      omega
    unfold markKind at hk
    rw [if_neg hwne, if_pos (by rw [hS, hT, hst])] at hk
    cases hk
  obtain ⟨ψ, h1, h2, h3, -, h6, h7, ⟨u, hu⟩⟩ := core_chart_a_any hl hD hD2 hca hph hst
  refine ⟨ψ, h1, h2, h3, h6, ?_, h7⟩
  rcases hu with hu | hu
  · exact Or.inl (by rw [hu, cellSchur_translate])
  · exact Or.inr (by rw [hu, cellSchur_translate, cellSchur_antitranspose])

/-- **Coincident or empty mark.** -/
theorem core_chart_collapse {χ : Chart} (hχ : χ.IsProperLegal) (hca : χ.ω.case = .a)
    (hk : markKind χ.ω ≠ .distinct) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram χ.parent) ∧
      ψ.period = χ.period ∧ ψ.ω.width = χ.ω.width ∧ CoreOuterCollapse χ.D ψ.D ∧
      ∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram χ.ω.E) := by
  obtain ⟨hD, hDc, hEc, hω⟩ := hχ
  have hD2 : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hDc
  by_cases hW : χ.ω.W = ∅
  · have hl : χ.ω.IsLegalEmpty := ⟨hω, hW⟩
    obtain ⟨ψ, h1, h2, h3, h4, h5, ⟨u, hu⟩⟩ := core_chart_empty_full hl hEc hD hD2
    refine ⟨ψ, h1, h2, h3, ?_, ?_, h5⟩
    · have a : ψ.ω.width = 0 := by simp [width, span, contents, h4]
      have b : χ.ω.width = 0 := by simp [width, span, contents, hW]
      rw [a, b]
    · unfold CoreOuterCollapse; rw [hu, cellSchur_translate]
  · have hl : χ.ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.mpr hW⟩
    obtain ⟨s, t, hph⟩ := hl.exists_phases
    obtain ⟨hS, hT⟩ := phase_eq hl hph
    have hst : s = t := by
      by_contra hne
      apply hk
      have hwne : χ.ω.width ≠ 0 := by
        have := hl.width_pos
        have : (χ.ω.width : ℤ) = χ.ω.widthZ := rfl
        omega
      unfold markKind
      rw [if_neg hwne, if_neg (by rw [hS, hT]; exact hne)]
    obtain ⟨ψ, h1, h2, h3, -, -, h6, h7, ⟨u, hu⟩⟩ :=
      core_chart_coin_full hl hD hD2 hca hph hst
    refine ⟨ψ, h1, h2, h3, h6, ?_, h7⟩
    unfold CoreOuterCollapse; rw [hu, cellSchur_translate]

/-- `CoreChartPairR2` for a distinct source mark and a collapsed fine mark. -/
theorem coreChartPair_distinct_collapse {F H : Diagram} {χ χ' : Chart} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hca : χ.ω.case = .a) (hca' : χ'.ω.case = .a) (hk : markKind χ.ω = .distinct)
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
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_distinct hχ hca hk
  obtain ⟨ψ', h1', h2', h3', h4', h5', h6'⟩ := core_chart_collapse hχ' hca' hk'
  refine ⟨zeroFreeDiagram_coreDiagram hFc, zeroFreeDiagram_coreDiagram hHc,
    cellSchur_coreDiagram_eq hFc hHc hs, ψ, ψ', h1, h1', ?_, ?_, h3, h3', h4, h4', h5, h5',
    h6, h6'⟩
  · rw [e1]; exact h2
  · rw [e2]; exact h2'

/-- `CoreChartPairR` for two distinct marks. -/
theorem coreChartPair_distinct {F H : Diagram} {χ χ' : Chart} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hca : χ.ω.case = .a) (hca' : χ'.ω.case = .a) (hk : markKind χ.ω = .distinct)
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
  obtain ⟨ψ, h1, h2, h3, h4, h5, h6⟩ := core_chart_distinct hχ hca hk
  obtain ⟨ψ', h1', h2', h3', h4', h5', h6'⟩ := core_chart_distinct hχ' hca' hk'
  refine ⟨zeroFreeDiagram_coreDiagram hFc, zeroFreeDiagram_coreDiagram hHc,
    cellSchur_coreDiagram_eq hFc hHc hs, ψ, ψ', h1, h1', ?_, ?_, h3, h3', h4, h4', h5, h5',
    h6, h6'⟩
  · rw [e1]; exact h2
  · rw [e2]; exact h2'

end SkewRibbonPeriod
