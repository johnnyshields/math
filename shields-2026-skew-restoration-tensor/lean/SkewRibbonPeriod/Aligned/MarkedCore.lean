-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/MarkedCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/MarkedCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/MarkedCore.lean (dependency closure of the cell admission)
import SkewMarkedFactor.ModifiedMap
import SkewRibbonPeriod.Core.CoreDiagram

/-!
# Mark-sensitive core reduction and its leading-term consequence

Formalizes `shields-2026-skew-ribbon-period.tex`, "Marks under core deletion"
(`sec:descent`, `lem:marked-core`) as a proposition, and states `lem:distinct-leading`
(`app:aligned`) against it.

`MarkedCore ω` says that a legal mark `ω` of period `p` and width `w` induces a legal mark `ω₀` on
the zero-free core of its inner, with the same period and width.  At distinct phases the outer is
retained as `D` or `AT(D)`, the choice `γ` depending on `ω` alone; at coincident phases and at
empty width it is replaced by `Core(D)`.  Each is a literal identity of composite cell sets, up to
translation, on core diagrams.

`DistinctLeading` states: if the fine mark has distinct phases, then for every nonzero
weighted-homogeneous `f` of weight `d`, the lowest ordinary-degree component of `Φ_η(f)` is
`ε^d Φ_{η₀}(ι_γ f)` and the lowest ordinary degree is `d r(U₀)`, where `ε = ±1` is a fixed core
phase.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- **`lem:marked-core`.** -/
def MarkedCore (ω : MarkedInner) : Prop :=
  ω.IsLegal → ∃ ω₀ : MarkedInner, ω₀.IsLegal ∧ ω₀.E = coreDiagram ω.E ∧
    ω₀.period = ω.period ∧ ω₀.width = ω.width ∧
    (∀ s t, ω.IsPhases s t → s ≠ t → ∃ γ : Bool, ∀ D : Diagram, IsConnectedSkew D →
      2 ≤ span D → ∃ v : ℤ × ℤ, coreDiagram (ω.compose D) =
        translate v (ω₀.compose (if γ then antitranspose D else D))) ∧
    (∀ D : Diagram, IsConnectedSkew D → 2 ≤ span D →
      (ω.W = ∅ ∨ ∃ s t, ω.IsPhases s t ∧ s = t) →
        ∃ v : ℤ × ℤ, coreDiagram (ω.compose D) = translate v (ω₀.compose (coreDiagram D)))

/-- The lowest ordinary degree of a polynomial: every generator has degree one. -/
noncomputable def ordLow (g : Lambda) : ℕ := sInf {d | homogeneousComponent d g ≠ 0}

/-- The lowest ordinary-degree component. -/
noncomputable def inOrd (g : Lambda) : Lambda := homogeneousComponent (ordLow g) g

/-- The carried involution `ι_γ`: the identity or `h_j ↦ e_j`. -/
noncomputable def carriedInvolution (γ : Bool) : Lambda →ₐ[ℚ] Lambda :=
  if γ then schurInvolution else AlgHom.id ℚ Lambda

/-- **`lem:distinct-leading`.** For a positive fine mark with distinct phases and its marked core
`(γ, η₀)`, there is a core phase `ε = ±1` such that, for every nonzero weighted-homogeneous `f` of
weight `d`, the initial form of `Φ_η(f)` is `ε^d Φ_{η₀}(ι_γ f)` and its ordinary order is
`d r(U₀)`. -/
def DistinctLeading : Prop :=
  ∀ (η η₀ : MarkedInner) (γ : Bool), η.IsLegalNonempty → η₀.IsLegal →
    η₀.E = coreDiagram η.E → η₀.period = η.period → η₀.width = η.width →
    (∃ s t, η.IsPhases s t ∧ s ≠ t) →
    (∀ D : Diagram, IsConnectedSkew D → 2 ≤ span D → ∃ v : ℤ × ℤ,
      coreDiagram (η.compose D) =
        translate v (η₀.compose (if γ then antitranspose D else D))) →
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ (d : ℕ) (f : Lambda), f ≠ 0 →
      IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) f d →
        inOrd (SkewMarkedFactor.compositionMap η f) =
          (ε : Lambda) ^ d * SkewMarkedFactor.compositionMap η₀ (carriedInvolution γ f) ∧
        ordLow (SkewMarkedFactor.compositionMap η f) = d * numRows η₀.E

end SkewRibbonPeriod
