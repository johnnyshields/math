-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Statements.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Statements.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Statements.lean (spanning ribbon head inclusions)
import SkewMarkedFactor.ModifiedMap
import SkewMarkedFactor.PrimitiveNormalization
import SkewRibbonPeriod.Defs
import SkewRibbonPeriod.Faithful.Faithful

/-!
# Statements of the aligned appendix

Formalizes `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction before minimality"
(`app:aligned`), as propositions: the pivot coefficient of the fine row map and `prop:full-image`.

`FreshPivotCoefficient η` says that the fine row map `Φ_η = compositionMap η` has `Φ_η(h_j)` of
degree one in the pivot `h_{jq+u}` and free of every larger generator, where `q` is the period and
`u` the overlap width of `η`; it is `modifiedGen_triangular`.
`FullImage` is the conclusion of `prop:full-image`: either an ordinary source is paired with a
mixed fine chart, or there are a reduced primitive polynomial `P`, irreducible, weighted
homogeneous, linear in `h_R` with generator span `R`, and a nonzero low polynomial `L` with
`Φ_η(P) = L s_E`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MvPolynomial

/-- The largest generator index occurring in a polynomial. -/
noncomputable def genSpan (f : Lambda) : ℕ := f.vars.sup fun k => (k : ℕ)

/-- Coefficients are integers with no common integer factor above one. -/
def IsPrimitiveIntegral (f : Lambda) : Prop :=
  SkewMarkedFactor.IntegralPolynomial f ∧ f ≠ 0 ∧
    ∀ n : ℕ, 1 < n → ¬ ∀ m, ∃ z : ℤ, f.coeff m = (n : ℚ) * z

/-- A polynomial using only generators of index below `d`. -/
def IsBelow (d : ℕ) (f : Lambda) : Prop :=
  f ∈ MvPolynomial.supported ℚ {k : ℕ+ | (k : ℕ) < d}

/-- The fresh pivot coefficients of the fine row map `Φ_η = compositionMap η`: `Φ_η(h_j)` has
degree one in the pivot `h_{jq+u}` and involves no larger generator. -/
def FreshPivotCoefficient (η : MarkedInner) (hη : η.IsLegal) : Prop :=
  (∀ j : ℕ+, degreeOf (pv (periodPNat η hη) η.width j)
      (SkewMarkedFactor.compositionMap η (X j)) = 1) ∧
    ∀ j k : ℕ+, pv (periodPNat η hη) η.width j < k →
      degreeOf k (SkewMarkedFactor.compositionMap η (X j)) = 0

/-- The fresh pivot coefficients exist for every legal mark. -/
theorem freshPivotCoefficient {η : MarkedInner} (hη : η.IsLegal) : FreshPivotCoefficient η hη := by
  obtain ⟨h1, h2⟩ := modifiedGen_triangular hη
  exact ⟨fun j => by simpa [SkewMarkedFactor.compositionMap_X] using h1 j,
    fun j k hk => by simpa [SkewMarkedFactor.compositionMap_X] using h2 j k hk⟩

/-- The hypotheses of `prop:full-image`: equal-Schur proper legal charts `F = D ∘_ω E`,
`H = C ∘_η U` of periods `p = k q` and overlap widths `w = b q + u`, with `D` a ribbon, `k ≥ 2`
and `0 ≤ b < k`. -/
def FullImageHyp (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) : Prop :=
  χ.IsProperLegal ∧ χ'.IsProperLegal ∧ χ.IsChartOf F ∧ χ'.IsChartOf H ∧
    cellSchur F = cellSchur H ∧ (χ.D.filter fun x => x + eCell ∈ χ.D) = ∅ ∧ 2 ≤ χ.D.card ∧
    2 ≤ k ∧ χ.period = k * χ'.period ∧ χ.ω.width = b * χ'.period.toNat + u ∧
    χ'.ω.width = u ∧ b < k ∧ u < χ'.period.toNat

/-- The conclusion of `prop:full-image` for `P`, `L` and `R = k + b`: `P` is primitive integral,
irreducible, weighted homogeneous (`wt h_j = j`), linear in `h_R` with generator span `R`, and `L`
is a nonzero low primitive polynomial with `Φ_η(P) = L s_E`. -/
def FullImageData (χ χ' : Chart) (u : ℕ) (P L : Lambda) (R : ℕ+) : Prop :=
  IsPrimitiveIntegral P ∧ Irreducible P ∧ genSpan P = R ∧ P.degreeOf R = 1 ∧
    (∃ d : ℕ, IsWeightedHomogeneous (fun j : ℕ+ => (j : ℕ)) P d) ∧
    L ≠ 0 ∧ IsPrimitiveIntegral L ∧ IsBelow χ'.period.toNat L ∧
    SkewMarkedFactor.compositionMap χ'.ω P = L * cellSchur χ.ω.E

/-- **`prop:full-image`.**  Either an ordinary source is paired with a mixed fine chart, or the
fine row map sends a primitive irreducible weighted-homogeneous polynomial `P`, linear in `h_R` of
span `R = k + b`, to a nonzero low polynomial times `s_E`. -/
def FullImage : Prop :=
  ∀ (F H : Diagram) (χ χ' : Chart) (k b u : ℕ), FullImageHyp F H χ χ' k b u →
      (¬ χ.ω.case.IsMixed ∧ χ'.ω.case.IsMixed) ∨
      ∃ (P L : Lambda) (R : ℕ+), (R : ℕ) = k + b ∧ FullImageData χ χ' u P L R

/-- **`lem:derivative-stock`.**  In the situation of `prop:full-image`, the derivative of `P` in
`h_R` is, up to a sign, a product of connected component functions of the fine outer interior,
each component at most once.  A one-cell component contributes `h_1`; a component of at least two
cells makes `Z ∘_η U` a proper legal chart. -/
def DerivativeStock : Prop :=
  ∀ (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b → FullImageData χ χ' u P L R →
    ∃ (ε : ℤ) (Z : Multiset Diagram), (ε = 1 ∨ ε = -1) ∧
      Z ≤ (edgeComponents (χ'.D.filter fun x => x + eCell ∈ χ'.D)).val ∧
      (∀ z ∈ Z, 2 ≤ z.card → (⟨z, χ'.ω⟩ : Chart).IsProperLegal) ∧
      (ε : Lambda) * pderiv R P = (Z.map cellSchur).prod

end SkewRibbonPeriod
