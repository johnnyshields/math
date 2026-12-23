-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/TwoBandClauses.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/TwoBandClauses.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/TwoBandClauses.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.TwoCoincidentLineFromBands
import SkewRibbonPeriod.Reduction.One.GeometryBands

/-!
# The two-coincident band geometry, split into its clauses

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:mark-pair`, `eq:two-coincident-counts`, `prop:two-coincident`): "Each such band is
consequently one connected actual proper component `B_i` of span `u`."

`TwoCoincidentBandGeometry` has four clauses.  The first, one span-`u` component per internal band
of the source, is `coin_source_band_single` (the source is a case-(a) coincident chart whose outer
is a ribbon; nothing about the other mark enters), so it is proved here.  The other three are named
inputs, each a statement about the same hypotheses: the `A`-periodicity of the source class
positions off the seams (`TwoClassPeriodic`), the transport `T` of the counterpart with `𝒫(g, u)`,
one component per band and `B`-periodic class positions (`TwoCounterpartBands`), and the reading
of the outer steps at the seams (`TwoSeamLine`).  `twoCoincidentLine_of_clauses` and
`counterpartRibbonLineTwo_of_clauses` take the ribbon classification and these three.

**Differs from the paper's route.**  The counterpart clause cannot be weakened to periodicity off
the counterpart's own seams: for coprime `A > B ≥ 2` and `L = m A = j B`, there are cut
sets `C`, `C'` with equal `ribQ`, `C` `A`-periodic off the multiples of `A` and `C'` `B`-periodic
off the multiples of `B`, neither empty nor whole (`A, B, μ = 3, 2, 2`;
`scripts/check_two_coincident_geometry.py`).  So the full `B`-periodicity of `T` is needed, which
is the shift of the counterpart at a line outer; at a ribbon outer it is the content of the
indicator argument itself.

Conditional on the cited ribbon classification.  Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- The hypotheses of `TwoCoincidentBandGeometry`, one comparison and one side. -/
def TwoBandHyp {n : ℕ} {F H : Diagram} {χ χ' : Chart} (_c : Comparison n F H χ χ')
    (P Q S : Diagram) (κ ρ χS : Chart) (A B g : ℕ) : Prop :=
  ((κ = χ ∧ ρ = χ' ∧ P = F ∧ Q = H) ∨ (κ = χ' ∧ ρ = χ ∧ P = H ∧ Q = F)) ∧
    markKind κ.ω = .coincident ∧ markKind ρ.ω = .coincident ∧
    IsTransportOf S P ∧ χS.D = κ.D ∧ CoinFrame S χS κ.ω.period κ.ω.width (span κ.D) ∧
    κ.period = ((A * g : ℕ) : ℤ) ∧ ρ.period = ((B * g : ℕ) : ℤ) ∧ Nat.Coprime A B ∧
    κ.ω.width < g ∧ HasPHeights S g κ.ω.width ∧
    span S = span κ.D * A * g + κ.ω.width ∧
    ¬ κ.period ∣ ρ.period ∧ ¬ ρ.period ∣ κ.period

/-- **The `A`-periodicity of the class positions of the two-coincident source** off the seams
(`lem:mark-pair`, "the original seam assignment"), a named input. -/
def TwoClassPeriodic : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ}, TwoBandHyp c P Q S κ ρ χS A B g →
      ∀ φ : Lambda, ∀ i, 0 < i → i + A < span κ.D * A → i % A ≠ 0 →
        (i ∈ classCuts S g κ.ω.width (span κ.D * A) φ ↔
          i + A ∈ classCuts S g κ.ω.width (span κ.D * A) φ)

/-- **The counterpart transport**: `𝒫(g, u)`, one span-`u` component per internal band and
`B`-periodic class positions, Schur-equal to the source.  A named input. -/
def TwoCounterpartBands : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ}, TwoBandHyp c P Q S κ ρ χS A B g →
      ∃ T : Diagram, cellSchur T = cellSchur S ∧ HasPHeights T g κ.ω.width ∧
        (∀ i, 0 < i → i < span κ.D * A →
          ∃ C, bandComponents T g κ.ω.width i = {C} ∧ span C = κ.ω.width) ∧
        ∀ φ : Lambda, PeriodicCuts B (span κ.D * A) (classCuts T g κ.ω.width (span κ.D * A) φ)

/-- **A class at every seam makes the outer a line**, a named input. -/
def TwoSeamLine : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ}, TwoBandHyp c P Q S κ ρ χS A B g →
      ∀ φ : Lambda, (∀ t, 1 ≤ t → t < span κ.D →
        t * A ∈ classCuts S g κ.ω.width (span κ.D * A) φ) → IsLine χS.D

/-- **`TwoCoincidentBandGeometry`** from its three remaining clauses; the first is
`coin_source_band_single`. -/
theorem twoCoincidentBandGeometry_of (h2 : TwoClassPeriodic) (h3 : TwoCounterpartBands)
    (h4 : TwoSeamLine) : TwoCoincidentBandGeometry := by
  intro n F H χ χ' c P Q S κ ρ χS A B g hside hk hk' hSP hSD cf hA hB hcop hug hPS hspS hnd1 hnd2
  have hyp : TwoBandHyp c P Q S κ ρ χS A B g :=
    ⟨hside, hk, hk', hSP, hSD, cf, hA, hB, hcop, hug, hPS, hspS, hnd1, hnd2⟩
  exact ⟨fun i hi0 hiL => coin_source_band_single hk cf hSD hA hug hPS hspS hi0 hiL,
    fun φ i hi hiA hm => h2 c hyp φ i hi hiA hm, h3 c hyp, fun φ h => h4 c hyp φ h⟩

/-- **`TwoCoincidentLine`** from the ribbon classification and the three clauses. -/
theorem twoCoincidentLine_of_clauses (hRC : RibbonClassification) (h2 : TwoClassPeriodic)
    (h3 : TwoCounterpartBands) (h4 : TwoSeamLine) : TwoCoincidentLine :=
  twoCoincidentLine_of_geometry hRC topSeamForm (twoCoincidentBandGeometry_of h2 h3 h4)

/-- **`CounterpartRibbonLineTwo`** from the ribbon classification and the three clauses. -/
theorem counterpartRibbonLineTwo_of_clauses (hRC : RibbonClassification) (h2 : TwoClassPeriodic)
    (h3 : TwoCounterpartBands) (h4 : TwoSeamLine) : CounterpartRibbonLineTwo :=
  counterpartRibbonLineTwo_of_geometry hRC topSeamForm (twoCoincidentBandGeometry_of h2 h3 h4)

end SkewRibbonPeriod
