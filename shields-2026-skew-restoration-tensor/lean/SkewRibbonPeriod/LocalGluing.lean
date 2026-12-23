-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/LocalGluing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/LocalGluing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/LocalGluing.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Defs

/-!
# Local gluing at one parent

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `prop:local-gluing`).

At one actual connected parent: equal-period proper charts have the same fiber; a supplied
proper period dividing another gives a literal chart through the divisor and reassociation;
nondividing periods with gcd greater than one yield a proper legal gcd chart; coprime proper
periods force line inners; and every proper-chart fiber through a source lies in each of its
prescribed source-minimal fibers.

**Differs from the paper's route.**  The gcd chart is produced with no exception for an
impossible attachment pairing, which is the stronger statement the gluing development proves.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`prop:local-gluing`.**  For proper legal charts `χ₁`, `χ₂` of one parent `F`. -/
theorem local_gluing {F : Diagram} {χ₁ χ₂ : Chart} (h₁ : χ₁.IsProperLegal)
    (h₂ : χ₂.IsProperLegal) (c₁ : χ₁.IsChartOf F) (c₂ : χ₂.IsChartOf F) :
    -- (1) equal periods give the same fiber
    (χ₁.period = χ₂.period →
      fiberClass cellSchur χ₁.ω (cellSchur χ₁.D) = fiberClass cellSchur χ₂.ω (cellSchur χ₂.D)) ∧
    -- (2) a divisor period gives a literal chart through it, reassociation and fiber inclusion
    (χ₁.period < χ₂.period → χ₁.period ∣ χ₂.period →
      ∃ (V : Diagram) (t : ℤ × ℤ), IsConnectedSkew V ∧ 2 ≤ V.card ∧
        χ₂.ω.E = SkewGluing.translate t (χ₁.ω.compose V) ∧
        (∃ (μ : MarkedInner) (γ : Diagram → Diagram),
          MarkedInner.IsReassociation (χ₁.ω.translate t) χ₂.ω V μ γ) ∧
        fiberClass cellSchur χ₂.ω (cellSchur χ₂.D) ⊆
          fiberClass cellSchur χ₁.ω (cellSchur χ₁.D)) ∧
    -- (3) nondividing periods with gcd above one give a proper legal gcd chart
    (¬ χ₁.period.toNat ∣ χ₂.period.toNat → ¬ χ₂.period.toNat ∣ χ₁.period.toNat →
      1 < Nat.gcd χ₁.period.toNat χ₂.period.toNat →
      ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧
        χ.period = (Nat.gcd χ₁.period.toNat χ₂.period.toNat : ℤ)) ∧
    -- (3) coprime proper periods force line inners
    (Int.gcd χ₁.period χ₂.period = 1 →
      ¬ χ₁.ω.case.IsMixed ∧ ¬ χ₂.ω.case.IsMixed ∧
        ((IsRowDiagram χ₁.ω.E ∧ IsRowDiagram χ₂.ω.E) ∨
          (IsColumnDiagram χ₁.ω.E ∧ IsColumnDiagram χ₂.ω.E))) :=
  ⟨h₁.equal_periods_same_fiber h₂ c₁ c₂,
    fun hlt hdvd => gluing_divisible h₁ h₂ c₁ c₂ hlt hdvd,
    fun hn₁ hn₂ hg => h₁.exists_gcd_root h₂ c₁ c₂ hn₁ hn₂ hg,
    fun hcop => h₁.coprime_periods_line h₂ c₁ c₂ hcop⟩

/-- **`prop:local-gluing` (4).**  Every proper-chart fiber through a source is contained in each
of its prescribed source-minimal fibers. -/
theorem local_gluing_domination {P : Lambda} {F : Diagram} (hF : connectedClass P F)
    {χ : Chart} (hχ : χ.IsSourceMinimal F) {χ' : Chart} (h' : χ'.IsProperLegal)
    (c' : χ'.IsChartOf F) :
    fiberClass cellSchur χ'.ω (cellSchur χ'.D) ⊆ fiberClass cellSchur χ.ω (cellSchur χ.D) :=
  ((source_minimal_domination P ⟨F, hF⟩ χ hχ).1 χ' h' c')

end SkewRibbonPeriod
