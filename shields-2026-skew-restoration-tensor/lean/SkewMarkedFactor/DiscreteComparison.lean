-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/DiscreteComparison.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/DiscreteComparison.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewMarkedFactor/DiscreteComparison.lean (spanning ribbon head inclusions)
import SkewMarkedFactor.DiscreteMixedRecovery
import SkewMarkedFactor.DiscreteHallActivity

/-!
# Discrete-outer comparison at a common period

«Discrete interiors at a common period» (`sec:discrete`, `prop:ordinary-probe`,
`thm:discrete-transport`).
-/

namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial

private theorem mode_two_active_iff {χ : Chart} (hχ : χ.IsProperOrdinary) :
    ModeTwoActive χ ↔ pDeriv 2 (cellSchur χ.D) ≠ 0 := by
  have hk : ((2 : ℕ+) : ℕ) ≤ χ.D.card := hχ.1.2.1
  exact probe_mode_active_iff hχ hk

/-- Every proper ordinary chart with a nonempty discrete interior admits one of the two
fraction-field probe decoders. -/
theorem ordinary_probe_available {χ : Chart} (hχ : χ.IsProperOrdinary)
    (hI : DiscreteInterior χ.D) (hN : (southeastInterior χ.D).Nonempty) :
    ModeTwoActive χ ∨ (¬ ModeTwoActive χ ∧
      ∃ d : powerExponent, Finsupp.weight degWeight d + 3 = χ.D.card ∧
        qScalar χ (Finsupp.single (3 : ℕ+) 1 + d) ≠ 0) := by
  by_cases h₂ : ModeTwoActive χ
  · exact Or.inl h₂
  · have h₂' : pDeriv 2 (cellSchur χ.D) = 0 := by
      by_contra hn
      exact h₂ ((mode_two_active_iff hχ).mpr hn)
    have h₃ := (discrete_hall_activity hχ.1.1 hI hN).resolve_left (by simpa using h₂')
    have ha : ((3 : ℕ+) : ℕ) ≤ χ.D.card :=
      (by decide : ((3 : ℕ+) : ℕ) ≤ 4).trans (four_le_card_of_interior hχ.1.1.1 hN)
    exact Or.inr ⟨h₂, (probe_mode_active_iff hχ ha).mpr h₃⟩

/-- Choose the outer for a probe using the first chart's mode and the given mark's attachment. -/
noncomputable def discreteProbeOuter (χ : Chart) (η : MarkedInner) : Diagram := by
  classical
  exact if χ.ω.case.IsMixed then probeRow
    else if pDeriv 2 (cellSchur χ.D) = 0 then probeHook else ordinaryProbeTwo η

/-- The prescribed probes agree, are proper, and lose at least a period of area. -/
theorem discrete_probe_pair {χ θ : Chart} (hχ : χ.IsProperReadoutLegal)
    (hθ : θ.IsProperReadoutLegal) (hI : DiscreteInterior χ.D)
    (hN : (southeastInterior χ.D).Nonempty)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    ProbePair χ θ (discreteProbeOuter χ χ.ω) (discreteProbeOuter χ θ.ω) := by
  classical
  by_cases hm : χ.ω.case.IsMixed
  · simpa [discreteProbeOuter, hm] using mixed_probe_pair_discrete hχ hθ hm hI hN hP hp
  · have ho : χ.IsProperOrdinary := ⟨hχ, hm⟩
    by_cases h₂ : pDeriv 2 (cellSchur χ.D) = 0
    · have h₃ := (discrete_hall_activity hχ.1 hI hN).resolve_left (by simpa using h₂)
      have hn : ¬ ModeTwoActive χ := fun h => (mode_two_active_iff ho).mp h h₂
      simpa [discreteProbeOuter, hm, h₂] using ordinary_probe_three_pair ho hθ hN hP hp hn h₃
    · have ha := (mode_two_active_iff ho).mpr h₂
      simpa [discreteProbeOuter, hm, h₂] using ordinary_probe_two_pair ho hθ hN hP hp ha

/-- `thm:discrete-transport`, allowing the parents to be translates of their charts. -/
theorem discrete_transport {χ θ : Chart} {F H : Diagram} (hχ : χ.IsProperReadoutLegal)
    (hθ : θ.IsProperReadoutLegal) (hF : χ.IsChartOf F) (hH : θ.IsChartOf H)
    (hI : DiscreteInterior χ.D) (hN : (southeastInterior χ.D).Nonempty)
    (hs : cellSchur H = cellSchur F) (hp : θ.period = χ.period) :
    (χ.ω.case.IsMixed ↔ θ.ω.case.IsMixed) ∧ cellSchur θ.ω.E = cellSchur χ.ω.E ∧
      (let X := discreteProbeOuter χ χ.ω
       let X' := discreteProbeOuter χ θ.ω
       ProbePair χ θ X X' ∧ IsConnectedSkew (χ.ω.compose X) ∧
         IsConnectedSkew (θ.ω.compose X') ∧ (χ.ω.compose X).card + χ.period.toNat ≤ F.card) ∧
      (((∃ u, θ.ω.E = translate u χ.ω.E) ∨ ∃ u, θ.ω.E = translate u (rotate χ.ω.E)) →
        fiberClass cellSchur θ.ω (cellSchur θ.D) = fiberClass cellSchur χ.ω (cellSchur χ.D) ∧
          F ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) ∧
          H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) := by
  have hP : cellSchur θ.parent = cellSchur χ.parent := by
    obtain ⟨u, hu⟩ := hF
    obtain ⟨v, hv⟩ := hH
    simpa only [hu, hv, cellSchur_translate] using hs
  obtain ⟨hmark, hE⟩ := discrete_inner_eq_at_period hχ hθ hI hP hp
  have hprobe := discrete_probe_pair hχ hθ hI hN hP hp
  refine ⟨hmark, hE, ⟨hprobe, readout_isConnectedSkew_compose hχ.2.2.2 hprobe.properLeft.1,
    readout_isConnectedSkew_compose hθ.2.2.2 hprobe.properRight.1, ?_⟩, ?_⟩
  · obtain ⟨u, hu⟩ := hF
    simpa only [hu, diagram_card_translate] using hprobe.smaller
  · intro he
    have hf := discrete_period_fiber_eq hχ hθ hI hP hp he
    exact ⟨hf, proper_chart_mem_fiber hχ hF, hf ▸ proper_chart_mem_fiber hθ hH⟩

end SkewMarkedFactor
