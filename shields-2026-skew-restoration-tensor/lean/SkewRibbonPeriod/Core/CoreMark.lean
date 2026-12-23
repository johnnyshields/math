-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreMark.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreMark.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreMark.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreDiagram
import SkewGluing.CommonFactorGraph

/-!
# The mark-sensitive core of a marked composition

Formalizes the statement of `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section
"Strict descent and actual realization" (`sec:descent`).

`MarkedCoreAt ω D` says that the zero-free core of `D ∘_ω E` has a proper legal chart `χ₀` with the
period and width of `ω`, whose marked inner is the core of `E` (up to translation) and whose outer
is, at positive distinct phases, `D` (`γ = false`) or `AT(D)` (`γ = true`) up to translation.  At
coincident phases and at empty width the outer is `Core(D)`; that clause is
`MarkedCoreCollapseAt`.  The form with one core mark serving every outer is
`SkewRibbonPeriod.MarkedCore`, proved in `Core/CoreUniform.lean`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- `lem:marked-core` at positive distinct phases. -/
def MarkedCoreAt (ω : MarkedInner) (D : Diagram) : Prop :=
  ∃ (γ : Bool) (χ₀ : Chart), χ₀.IsProperLegal ∧ χ₀.IsChartOf (coreDiagram (ω.compose D)) ∧
    χ₀.ω.period = ω.period ∧ χ₀.ω.width = ω.width ∧
    (∃ u : ℤ × ℤ, χ₀.ω.E = translate u (coreDiagram ω.E)) ∧
    (∃ u : ℤ × ℤ, χ₀.D = translate u (if γ then antitranspose D else D))

/-- `lem:marked-core` at a coincident or empty mark: the outer is the core of `D`. -/
def MarkedCoreCollapseAt (ω : MarkedInner) (D : Diagram) : Prop :=
  ∃ χ₀ : Chart, χ₀.IsProperLegal ∧ χ₀.IsChartOf (coreDiagram (ω.compose D)) ∧
    χ₀.ω.period = ω.period ∧ χ₀.ω.width = ω.width ∧
    (∃ u : ℤ × ℤ, χ₀.ω.E = translate u (coreDiagram ω.E)) ∧
    (∃ u : ℤ × ℤ, χ₀.D = translate u (coreDiagram D))

end SkewRibbonPeriod
