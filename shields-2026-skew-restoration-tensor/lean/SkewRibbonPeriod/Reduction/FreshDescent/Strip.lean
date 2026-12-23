-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/FreshDescent/Strip.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/FreshDescent/Strip.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/FreshDescent/Strip.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.FreshDescent.QuotientEq
import SkewRibbonPeriod.LocalGluing

/-!
# Stripping a supplied factor

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:fresh-descent`): the period of the lower mark of a reassociation is the
quotient of the periods, and the displayed chart of the quotient parent is proper legal.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem span_gamma {γ : Diagram → Diagram} {μ : MarkedInner} {ω η : MarkedInner} {V : Diagram}
    (h : IsReassociation ω η V μ γ) {C : Diagram} (_hC : IsConnectedSkew C) :
    span (γ C) = span C := by
  rcases h.gamma with h1 | ⟨h1, -⟩
  · rw [h1]; rfl
  · rw [h1]; exact span_antitranspose

/-- **The period of the lower mark.**  In a reassociation `η ∘ C = ω ∘ (μ ∘ γ C)` of legal marks,
`period η = period μ · period ω`. -/
theorem reassociation_key {ω η μ : MarkedInner} {V : Diagram} {γ : Diagram → Diagram}
    (hω : ω.IsLegal) (hη : η.IsLegal) (h : IsReassociation ω η V μ γ) :
    ∀ m : ℕ, 1 ≤ m →
      ((m : ℤ) * η.period + η.width) =
        ((m : ℤ) * μ.period + μ.width) * ω.period + ω.width := by
    intro m hm
    have hC : IsConnectedSkew (rowCells 0 (m : ℤ)) := isConnectedSkew_rowCells (by omega)
    have hsp : span (rowCells 0 (m : ℤ)) = m := by rw [span_rowCells]; simp
    have hγ := h.connected_gamma hC
    have e := h.compose_eq _ hC
    have s1 := span_compose hC hη
    have s2 := span_compose hγ h.legal
    have s3 := span_compose (h.legal.isConnectedSkew_compose hγ) hω
    rw [e, s3, s2, span_gamma h hC, hsp] at s1
    linarith

theorem reassociation_period {ω η μ : MarkedInner} {V : Diagram} {γ : Diagram → Diagram}
    (hω : ω.IsLegal) (hη : η.IsLegal) (h : IsReassociation ω η V μ γ) :
    η.period = μ.period * ω.period := by
  have key := reassociation_key hω hη h
  have k1 := key 1 le_rfl
  have k2 := key 2 (by norm_num)
  push_cast at k1 k2
  nlinarith

/-- **The width of the upper mark.**  In a reassociation `η ∘ C = ω ∘ (μ ∘ γ C)` of legal marks,
`width η = width μ · period ω + width ω`. -/
theorem reassociation_width {ω η μ : MarkedInner} {V : Diagram} {γ : Diagram → Diagram}
    (hω : ω.IsLegal) (hη : η.IsLegal) (h : IsReassociation ω η V μ γ) :
    (η.width : ℤ) = μ.width * ω.period + ω.width := by
  have k1 := reassociation_key hω hη h 1 le_rfl
  have hp := reassociation_period hω hη h
  push_cast at k1
  rw [hp] at k1
  linarith

/-- **Stripping the fresh factor from a displayed chart, with the width.**  Let `ψ`, `χ` be proper
legal charts of `F` with `ψ.period < χ.period` and `ψ.period ∣ χ.period`.  Then `F = ψ.ω ∘ A` (up to
translation) for the parent `A` of a proper legal chart `χ₁` of period `χ.period / ψ.period` whose
outer is the outer of `χ` or its antitransposition; the width of the native of `χ` is `width χ₁ ·
period ψ + width ψ`. -/
theorem strip_fresh_width {F : Diagram} {ψ χ : Chart} (hψ : ψ.IsProperLegal) (hχ : χ.IsProperLegal)
    (hψF : ψ.IsChartOf F) (hχF : χ.IsChartOf F) (hlt : ψ.period < χ.period)
    (hdvd : ψ.period ∣ χ.period) :
    ∃ (χ₁ : Chart) (t : ℤ × ℤ), χ₁.IsProperLegal ∧ χ₁.period * ψ.period = χ.period ∧
      SameUpToAT χ.D χ₁.D ∧ F = translate t (ψ.ω.compose χ₁.parent) ∧
      (∃ t' : ℤ × ℤ, χ.ω.E = translate t' (ψ.ω.compose χ₁.ω.E)) ∧
      (χ.ω.width : ℤ) = χ₁.ω.width * ψ.period + ψ.ω.width := by
  obtain ⟨V, t, hV, hV2, hE, ⟨μ, γ, hr⟩, -⟩ := (local_gluing hψ hχ hψF hχF).2.1 hlt hdvd
  have hω₁ : (ψ.ω.translate t).IsLegal := isLegal_translate t hψ.2.2.2
  have hγD := hr.connected_gamma hχ.1
  have hper := reassociation_period hω₁ hχ.2.2.2 hr
  have hcard : 2 ≤ (γ χ.D).card := by
    rcases hr.gamma with h1 | ⟨h1, -⟩
    · rw [h1]; exact hχ.2.1
    · rw [h1, card_antitranspose]; exact hχ.2.1
  obtain ⟨s, hs⟩ := hχF
  refine ⟨⟨γ χ.D, μ⟩, s + t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨hγD, hcard, by change 2 ≤ μ.E.card; rw [hr.inner]; exact hV2, hr.legal⟩
  · change μ.period * ψ.period = χ.period
    have : (ψ.ω.translate t).period = ψ.ω.period := period_translate t _
    rw [this] at hper
    exact hper.symm
  · rcases hr.gamma with h1 | ⟨h1, -⟩
    · exact Or.inl (by rw [h1]; rfl)
    · exact Or.inr (by rw [h1])
  · have e := hr.compose_eq χ.D hχ.1
    have e2 : (ψ.ω.translate t).compose (μ.compose (γ χ.D)) =
        translate t (ψ.ω.compose (μ.compose (γ χ.D))) := compose_translate t _ _
    rw [hs]
    change translate s (χ.ω.compose χ.D) = translate (s + t) (ψ.ω.compose (μ.compose (γ χ.D)))
    rw [e, e2, SkewGluing.translate_translate]
  · refine ⟨t, ?_⟩
    change χ.ω.E = translate t (ψ.ω.compose μ.E)
    rw [hr.inner]
    exact hE
  · have hw := reassociation_width hω₁ hχ.2.2.2 hr
    rw [width_translate, period_translate] at hw
    exact hw

/-- **Stripping the fresh factor from a displayed chart.** -/
theorem strip_fresh {F : Diagram} {ψ χ : Chart} (hψ : ψ.IsProperLegal) (hχ : χ.IsProperLegal)
    (hψF : ψ.IsChartOf F) (hχF : χ.IsChartOf F) (hlt : ψ.period < χ.period)
    (hdvd : ψ.period ∣ χ.period) :
    ∃ (χ₁ : Chart) (t : ℤ × ℤ), χ₁.IsProperLegal ∧ χ₁.period * ψ.period = χ.period ∧
      SameUpToAT χ.D χ₁.D ∧ F = translate t (ψ.ω.compose χ₁.parent) ∧
      ∃ t' : ℤ × ℤ, χ.ω.E = translate t' (ψ.ω.compose χ₁.ω.E) := by
  obtain ⟨χ₁, t, h1, h2, h3, h4, h5, -⟩ := strip_fresh_width hψ hχ hψF hχF hlt hdvd
  exact ⟨χ₁, t, h1, h2, h3, h4, h5⟩

end SkewRibbonPeriod
