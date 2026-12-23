-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/BetaLanding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/BetaLanding.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/BetaLanding.lean (dependency closure of the cell admission)
import SkewPeriodComparison.CornerData
import SkewPeriodComparison.EmptySourceMixed
import GluingCore.Divisible

/-!
# Beta landing and the divisible-period exclusion

The lower-area clauses of `prop:beta-reduction` in
`shields-2026-skew-period-comparison.tex`. The inherited child is already rooted, so only
restoration and rooted key invariance from `def:lower-package` are needed.
-/

namespace SkewPeriodComparison.BetaLanding

open GluingCore

/-- A smaller connected mate lies in the fiber of its prescribed source-minimal child, using
only lower-area restoration and rooted key invariance. -/
theorem land_inherited_child {E : Diagram} {child : Chart} {n : ℕ}
    (hE : IsConnectedSkew E) (hmin : child.IsSourceMinimal child.parent)
    (hs : cellSchur child.parent = cellSchur E) (hArea : E.card < n)
    (hLower : EmptySourceMixed.LowerLanding n) :
    E ∈ fiberClass cellSchur child.ω (cellSchur child.D) := by
  have hChild : connectedClass (cellSchur E) child.parent :=
    ⟨hmin.1.2.2.2.isConnectedSkew_compose hmin.1.1, hs⟩
  have hMember : connectedClass (cellSchur E) E := ⟨hE, rfl⟩
  have hFiber := (restoration_and_key_iff (cellSchur E)).mp (hLower E hE hArea)
  exact (hFiber child.parent child hChild hmin E).mp hMember

/-- If the literal inner of a source-minimal chart has a proper chart of strictly smaller
period, its period cannot divide the source period: aligned reassociation on the literal
parent would yield a chart with smaller score. -/
theorem not_dvd_of_inner_chart {χ ρ : Chart} (hχ : χ.IsSourceMinimal χ.parent)
    (hρ : ρ.IsProperLegal) (hE : ρ.IsChartOf χ.ω.E) (hlt : ρ.period < χ.period) :
    ¬ ρ.period ∣ χ.period := by
  intro hd
  obtain ⟨t, ht⟩ := hE
  let ω := ρ.ω.translate t
  have hω : ω.IsLegal := MarkedInner.isLegal_translate t hρ.2.2.2
  have hωp : ω.period = ρ.period := MarkedInner.period_translate t ρ.ω
  have hInner : χ.ω.E = ω.compose ρ.D := by
    change χ.ω.E = (ρ.ω.translate t).compose ρ.D
    rw [MarkedInner.compose_translate]
    exact ht
  obtain ⟨a, ha⟩ := hd
  have hAlign : content χ.ω.v = a * ω.period := by
    change χ.period = a * ω.period
    rw [hωp, mul_comm]
    exact ha
  obtain ⟨μ, γ, hr⟩ := hω.aligned hρ.1 hχ.1.2.2.2 hInner hAlign
  have hOuter := hr.connected_gamma hχ.1.1
  let ϕ : Chart := ⟨μ.compose (γ χ.D), ω⟩
  have hϕ : ϕ.IsProperLegal := by
    refine ⟨hr.legal.isConnectedSkew_compose hOuter, ?_, ?_, hω⟩
    · change 2 ≤ (μ.compose (γ χ.D)).card
      calc
        2 ≤ μ.E.card := by rw [hr.inner]; exact hρ.2.1
        _ ≤ (μ.compose (γ χ.D)).card := MarkedInner.card_le_compose hOuter.2.1
    · change 2 ≤ (GluingCore.translate t ρ.ω.E).card
      rw [GluingCore.translate, Finset.card_image_of_injective _ (add_left_injective _)]
      exact hρ.2.2.1
  have hϕχ : ϕ.IsChartOf χ.parent := by
    refine ⟨0, ?_⟩
    rw [GluingCore.translate_zero]
    exact hr.compose_eq χ.D hχ.1.1
  have hϕp : ϕ.period = ρ.period := hωp
  have hd' : ϕ.period.toNat ∣ χ.period.toNat := by
    exact_mod_cast (show (ϕ.period.toNat : ℤ) ∣ (χ.period.toNat : ℤ) by
      rw [hϕ.period_toNat, hχ.1.period_toNat, hϕp]
      exact ⟨a, ha⟩)
  have hlt' : ϕ.period.toNat < χ.period.toNat := by
    exact_mod_cast (show (ϕ.period.toNat : ℤ) < (χ.period.toNat : ℤ) by
      rwa [hϕ.period_toNat, hχ.1.period_toNat, hϕp])
  have hScore := score_lt_of_dvd (N := span χ.parent) hd' hlt'
  rw [← hϕ.score_eq hϕχ, ← hχ.1.score_eq hχ.2.1] at hScore
  exact (not_le.mpr hScore) (hχ.2.2 ϕ hϕ hϕχ)

/-- `prop:beta-reduction`, including lower-area landing and the exclusion of `q ∣ p`.
The beta branch retains the extracted child, its source minimum and its area bound. Its
landing is membership of the literal `E` in the prescribed fiber, not only Schur equivalence. -/
theorem beta_reduction_with_landing {χ ψ : Chart}
    (hχ : χ.IsSourceMinimal χ.parent) (hψ : ψ.IsSourceMinimal ψ.parent)
    (hs : cellSchur χ.parent = cellSchur ψ.parent) (hlt : ψ.period < χ.period)
    (hnl : ¬ LineInner ψ.ω) (hd : CornerGluing.HasDiscreteInterior χ.D)
    (hne : (CornerGluing.diagramInterior χ.D).Nonempty)
    (hLower : EmptySourceMixed.LowerLanding χ.parent.card) :
    (¬ ψ.period ∣ χ.period) ∧
      ∃ V : Diagram, V ∈ edgeComponents (CornerGluing.diagramInterior ψ.D) ∧
        IsConnectedSkew V ∧ cellSchur χ.ω.E = cellSchur (ψ.ω.compose V) ∧
        (span χ.ω.E : ℤ) = χ.period + χ.ω.width ∧
        χ.period + χ.ω.width = (span V : ℤ) * ψ.period + ψ.ω.width ∧
        (span V = 1 → cellSchur χ.ω.E = cellSchur ψ.ω.E ∧
          ψ.period < χ.period ∧ χ.period < 2 * ψ.period) ∧
        (2 ≤ span V → (⟨V, ψ.ω⟩ : Chart).IsSourceMinimal (ψ.ω.compose V) ∧
          (ψ.ω.compose V).card = χ.ω.E.card ∧ χ.ω.E.card < χ.parent.card ∧
          χ.ω.E ∈ fiberClass cellSchur ψ.ω (cellSchur V)) := by
  obtain ⟨V, hComp, hV, hEq, hClock, hOne, hMany⟩ :=
    GluingCore.beta_reduction hχ hψ hs hlt hnl hd hne
  have hMany' (hm : 2 ≤ span V) :
      (⟨V, ψ.ω⟩ : Chart).IsSourceMinimal (ψ.ω.compose V) ∧
        (ψ.ω.compose V).card = χ.ω.E.card ∧ χ.ω.E.card < χ.parent.card ∧
        χ.ω.E ∈ fiberClass cellSchur ψ.ω (cellSchur V) := by
    obtain ⟨hmin, hCard, hArea⟩ := hMany hm
    exact ⟨hmin, hCard, hArea,
      land_inherited_child (child := ⟨V, ψ.ω⟩) hχ.1.2.2.2.1.1 hmin hEq.symm hArea hLower⟩
  refine ⟨?_, V, hComp, hV, hEq, hχ.1.2.2.2.1.span_eq, hClock, hOne, hMany'⟩
  · by_cases hm : span V = 1
    · intro hdiv
      obtain ⟨a, ha⟩ := hdiv
      have hq : 0 < ψ.period := hψ.1.2.2.2.period_pos
      have hUpper := (hOne hm).2.2
      have ha₂ : 2 ≤ a := by
        by_contra! hn
        have hle := mul_le_mul_of_nonneg_left (show a ≤ 1 by omega) hq.le
        rw [mul_one, ← ha] at hle
        omega
      have hle := mul_le_mul_of_nonneg_left ha₂ hq.le
      rw [← ha, mul_comm ψ.period 2] at hle
      omega
    · have hPos : 0 < span V := Finset.card_pos.mpr (hV.2.1.image content)
      obtain ⟨hmin, -, -, hFiber⟩ := hMany' (by omega)
      obtain ⟨ρ, hp, hρE, -, -, hρq⟩ := exists_transfer_chart hmin.1 hFiber
      change ρ.period = ψ.period at hρq
      rw [← hρq]
      exact not_dvd_of_inner_chart hχ hp hρE (hρq.symm ▸ hlt)

end SkewPeriodComparison.BetaLanding
