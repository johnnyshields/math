-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/DiscreteMixedRecovery.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/DiscreteMixedRecovery.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.DiscreteEulerSign
import SkewMarkedFactor.DiscreteTransport

/-!
# Mixed factor recovery and rigid-inner comparison

«Discrete interiors at a common period» (`sec:discrete`, `prop:mixed-discrete`,
`cor:discrete-rigid`) of `shields-2026-skew-marked-factor.tex`.
-/

namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial

/-- A discrete first outer suffices for recovery of the factors and phase from equal mixed
parents. The second outer need only be connected. -/
theorem mixed_factor_recovery_discrete {η θ : MarkedInner} (h : η.IsLegal) (h' : θ.IsLegal)
    (hm : η.case.IsMixed) (hm' : θ.case.IsMixed) {D D' : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (hI : DiscreteInterior D) {s t s' t' : ℤ}
    (hph : η.dForm.IsPhases s t) (hph' : θ.dForm.IsPhases s' t')
    (hp : η.period = θ.period)
    (hP : cellSchur (η.compose D) = cellSchur (θ.compose D')) :
    D.card = D'.card ∧ cellSchur η.E = cellSchur θ.E ∧ cellSchur D = cellSchur D' ∧
      s - t = s' - t' ∧ mixedChi η = mixedChi θ := by
  have hpp : (0 : ℚ) < (η.period : ℚ) := by exact_mod_cast h.period_pos
  obtain ⟨hρ, hρp⟩ := mixed_phase_bounds h hm hph
  have hρ₀ : (0 : ℚ) < ((s - t : ℤ) : ℚ) := by exact_mod_cast hρ
  have hρ₁ : (((s - t : ℤ) : ℚ)) < (η.period : ℚ) := by exact_mod_cast hρp
  exact mixed_factor_eq_of_nonzero_specialization h h' hm hm' hD hD' hph hph'
    (discrete_mixed_terminal_specialization hD hI hpp.ne'
      (div_pos hρ₀ hpp) ((div_lt_one hpp).mpr hρ₁)) hp hP

/-- The lower and upper bounds on `ρ/p` in the positive-phase convention. -/
private theorem mixed_fractional_phase {η : MarkedInner} (h : η.IsLegal) (hm : η.case.IsMixed)
    {s t : ℤ} (hph : η.dForm.IsPhases s t) :
    (η.period : ℚ) ≠ 0 ∧ 0 < ((s - t : ℤ) : ℚ) / (η.period : ℚ) ∧
      ((s - t : ℤ) : ℚ) / (η.period : ℚ) < 1 := by
  have hp : (0 : ℚ) < (η.period : ℚ) := by exact_mod_cast h.period_pos
  obtain ⟨hρ₀, hρ₁⟩ := mixed_phase_bounds h hm hph
  exact ⟨hp.ne', div_pos (by exact_mod_cast hρ₀) hp, (div_lt_one hp).2 (by exact_mod_cast hρ₁)⟩

/-- `prop:mixed-discrete`: a nonempty discrete interior supplies the actual normalization and
the mixed row-two probe, without an activity hypothesis. -/
theorem mixed_probe_discrete {η : MarkedInner} (h : η.IsLegal) (hm : η.case.IsMixed)
    {D : Diagram} (hD : IsConnectedSkew D) (hI : DiscreteInterior D)
    (hN : (southeastInterior D).Nonempty) {s t : ℤ} (hph : η.dForm.IsPhases s t) :
    ∃ τ α β : ℚ, τ ≠ 0 ∧ α ≠ 0 ∧
      (mixedOp (η.period : ℚ) ((s - t : ℤ) : ℚ) 1)^[D.card] (cellSchur D) = C τ ∧
      (mixedOp (η.period : ℚ) ((s - t : ℤ) : ℚ) 1)^[D.card - 2] (cellSchur D) =
        C α * hPos 2 + C β * hPos 1 ^ 2 ∧
      mixedProbeValue η.period.toNat D.card (cellSchur (η.compose D)) (cellSchur η.E)
        (mixedChi η) τ α β =
        algebraMap Lambda ReadoutField (normalizerRow η * cellSchur (η.compose probeRow)) := by
  obtain ⟨hp, hx₀, hx₁⟩ := mixed_fractional_phase h hm hph
  obtain ⟨hκ, α, β, hα, htwo⟩ := discrete_weighted_activity hD hI hN hp hx₀ hx₁
  have htop := mixedOp_iterate_terminal hp (ρ := ((s - t : ℤ) : ℚ))
    (isWeightedHomogeneous_cellSchur hD.1)
  have hf : ((D.card.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero D.card
  have hτ := mul_ne_zero (mul_ne_zero hf (pow_ne_zero D.card hp)) hκ
  have ha : 2 ≤ D.card := (by decide : 2 ≤ 4).trans (four_le_card_of_interior hD.1 hN)
  exact ⟨_, α, β, hτ, hα, htop, htwo, mixed_probe_display h hm hph hD ha hτ hα htop htwo⟩

/-- The exact normalized probe recovered from the first mixed chart also reads the second. -/
theorem mixed_normalized_probe_eq_discrete {η θ : MarkedInner}
    (h : η.IsLegal) (h' : θ.IsLegal) (hm : η.case.IsMixed) (hm' : θ.case.IsMixed)
    {D D' : Diagram} (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (hI : DiscreteInterior D) (hN : (southeastInterior D).Nonempty)
    {s t s' t' : ℤ} (hph : η.dForm.IsPhases s t) (hph' : θ.dForm.IsPhases s' t')
    (hp : η.period = θ.period)
    (hP : cellSchur (η.compose D) = cellSchur (θ.compose D')) :
    normalizerRow η * cellSchur (η.compose probeRow) =
      normalizerRow θ * cellSchur (θ.compose probeRow) := by
  obtain ⟨hpq, hx₀, hx₁⟩ := mixed_fractional_phase h hm hph
  obtain ⟨hκ, α, β, hα, htwo⟩ := discrete_weighted_activity hD hI hN hpq hx₀ hx₁
  have ha : 2 ≤ D.card := (by decide : 2 ≤ 4).trans (four_le_card_of_interior hD.1 hN)
  exact mixed_probe_eq_of_nonzero_specialization h h' hm hm' hD hD' ha
    hph hph' hκ hp hP hα htwo

/-- The mixed branch of `thm:discrete-transport` has the prescribed proper row-two probes,
with equal Schur functions and an area drop of at least one period. -/
theorem mixed_probe_pair_discrete {χ θ : Chart}
    (hχ : χ.IsProperReadoutLegal) (hθ : θ.IsProperReadoutLegal) (hm : χ.ω.case.IsMixed)
    (hI : DiscreteInterior χ.D) (hN : (southeastInterior χ.D).Nonempty)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    ProbePair χ θ probeRow probeRow := by
  have hl := readoutLegal_isLegal_of_mixed hχ.2.2.2 hm
  obtain ⟨s, t, hph, -⟩ := mixed_rho_exists hl hm
  obtain ⟨hpq, hx₀, hx₁⟩ := mixed_fractional_phase hl hm hph
  obtain ⟨hκ, α, β, hα, htwo⟩ := discrete_weighted_activity hχ.1 hI hN hpq hx₀ hx₁
  exact mixed_probe_pair_of_activity hχ hθ hm hN hP hp hph hκ hα htwo

/-- The mark class and the inner Schur function agree for both branches of the comparison. -/
theorem discrete_inner_eq_at_period {χ θ : Chart} (hχ : χ.IsProperReadoutLegal)
    (hθ : θ.IsProperReadoutLegal) (hI : DiscreteInterior χ.D)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period) :
    (χ.ω.case.IsMixed ↔ θ.ω.case.IsMixed) ∧ cellSchur θ.ω.E = cellSchur χ.ω.E := by
  have hmatch := equal_parent_mixed_iff hχ hθ hP hp
  refine ⟨hmatch, ?_⟩
  by_cases hm : χ.ω.case.IsMixed
  · have hm' := hmatch.mp hm
    have hl := readoutLegal_isLegal_of_mixed hχ.2.2.2 hm
    have hl' := readoutLegal_isLegal_of_mixed hθ.2.2.2 hm'
    obtain ⟨s, t, hph, -⟩ := mixed_rho_exists hl hm
    obtain ⟨s', t', hph', -⟩ := mixed_rho_exists hl' hm'
    exact (mixed_factor_recovery_discrete hl hl' hm hm' hχ.1 hθ.1 hI hph hph'
      hp.symm hP.symm).2.1.symm
  · exact ordinary_inner_eq_at_period ⟨hχ, hm⟩ hθ hP hp

/-- Marked fibers agree as soon as the inners are translates or rotated translates; no activity
of a small probe is needed for this part of the comparison. -/
theorem discrete_period_fiber_eq {χ θ : Chart} (hχ : χ.IsProperReadoutLegal)
    (hθ : θ.IsProperReadoutLegal) (hI : DiscreteInterior χ.D)
    (hP : cellSchur θ.parent = cellSchur χ.parent) (hp : θ.period = χ.period)
    (hinner : (∃ t, θ.ω.E = translate t χ.ω.E) ∨ ∃ t, θ.ω.E = translate t (rotate χ.ω.E)) :
    fiberClass cellSchur θ.ω (cellSchur θ.D) = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  by_cases hm : χ.ω.case.IsMixed
  · have hm' := (equal_parent_mixed_iff hχ hθ hP hp).mp hm
    have hl := readoutLegal_isLegal_of_mixed hχ.2.2.2 hm
    have hl' := readoutLegal_isLegal_of_mixed hθ.2.2.2 hm'
    obtain ⟨s, t, hph, -⟩ := mixed_rho_exists hl hm
    obtain ⟨s', t', hph', -⟩ := mixed_rho_exists hl' hm'
    obtain ⟨-, -, hQ, -, -⟩ := mixed_factor_recovery_discrete hl hl' hm hm' hχ.1 hθ.1 hI
      hph hph' hp.symm hP.symm
    exact mixed_fiber_eq hχ.2.2.2 hθ.2.2.2 hm hp hinner hQ.symm
  · exact common_period_fiber_eq_of_inner ⟨hχ, hm⟩ hθ hP hp hinner

/-- `cor:discrete-rigid`: rigidity identifies the actual marked fiber for both mark classes. -/
theorem discrete_rigid_transport {χ θ : Chart} {F H : Diagram}
    (hχ : χ.IsProperReadoutLegal) (hθ : θ.IsProperReadoutLegal) (hI : DiscreteInterior χ.D)
    (hF : χ.IsChartOf F) (hH : θ.IsChartOf H) (hp : θ.period = χ.period)
    (hs : cellSchur H = cellSchur F) (hrigid : ConnectedInnerRigid χ.ω.E) :
    F ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) ∧
      H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hP : cellSchur θ.parent = cellSchur χ.parent := by
    obtain ⟨v, hv⟩ := hF
    obtain ⟨w, hw⟩ := hH
    simpa only [hv, hw, cellSchur_translate] using hs
  by_cases hm : χ.ω.case.IsMixed
  · have hm' := (equal_parent_mixed_iff hχ hθ hP hp).mp hm
    have hl := readoutLegal_isLegal_of_mixed hχ.2.2.2 hm
    have hl' := readoutLegal_isLegal_of_mixed hθ.2.2.2 hm'
    obtain ⟨s, t, hph, -⟩ := mixed_rho_exists hl hm
    obtain ⟨s', t', hph', -⟩ := mixed_rho_exists hl' hm'
    obtain ⟨-, hE, hQ, -, -⟩ := mixed_factor_recovery_discrete hl hl' hm hm' hχ.1 hθ.1 hI
      hph hph' hp.symm hP.symm
    have hf := mixed_fiber_eq hχ.2.2.2 hθ.2.2.2 hm hp
      (hrigid θ.ω.E (MarkAtlas.inner_connected hθ.2.2.2) hE.symm) hQ.symm
    exact ⟨proper_chart_mem_fiber hχ hF, hf ▸ proper_chart_mem_fiber hθ hH⟩
  · exact common_period_transport ⟨hχ, hm⟩ hF hrigid hs hθ hH hp

end SkewMarkedFactor
