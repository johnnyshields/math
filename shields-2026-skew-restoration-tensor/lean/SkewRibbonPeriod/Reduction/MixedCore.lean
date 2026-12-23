-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/MixedCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/MixedCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/MixedCore.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreUniform
import SkewRibbonPeriod.Reduction.CoreChartAll

/-!
# The core chart of a mixed chart

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `lem:marked-core`) for a mixed mark.

`mixedCoreChart` discharges `MixedCoreChart`: a positive mixed mark has distinct phases, so
`coreUniform_distinct` gives one core mark `ω₀` with `Core(D ∘_ω E)` a translate of
`D' ∘_{ω₀} Core(E)`, `D'` the outer or its antitransposition.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **`lem:marked-core`, mixed marks.** -/
theorem mixedCoreChart : MixedCoreChart := by
  intro χ hχ hm
  obtain ⟨hD, hDc, hEc, hω⟩ := hχ
  have hD2 : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hDc
  have hl : χ.ω.IsLegalNonempty := ⟨hω, W_nonempty_of_mixed ⟨hD, hDc, hEc, hω⟩ hm⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hst : s ≠ t := by have := hl.phases_lt hm hph; omega
  obtain ⟨γ, ω₀, h1, h2, h3, h4, h5⟩ := coreUniform_distinct hl hph hst
  obtain ⟨v, hv⟩ := h5 χ.D hD hD2
  have hE : IsConnectedSkew χ.ω.E := hω.1.1
  refine ⟨⟨if γ then antitranspose χ.D else χ.D, ω₀⟩, ⟨?_, ?_, ?_, h1⟩, ⟨v, hv⟩, h3, h4, ?_,
    ⟨0, by rw [SkewGluing.translate_zero]; exact h2⟩⟩
  · cases γ
    · exact hD
    · exact isConnectedSkew_antitranspose hD
  · cases γ
    · exact hDc
    · simpa [card_antitranspose] using hDc
  · change 2 ≤ ω₀.E.card
    rw [h2, card_coreDiagram hE]; exact hEc
  · cases γ
    · exact SameUpToAT.toFn (Or.inl rfl)
    · exact SameUpToAT.toFn (Or.inr rfl)

end SkewRibbonPeriod
