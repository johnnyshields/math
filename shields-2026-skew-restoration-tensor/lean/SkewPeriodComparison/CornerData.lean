-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/CornerData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/CornerData.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/CornerData.lean (dependency closure of the cell admission)
import CornerGluing.CofactorAssembly
import CornerGluing.IntegralSchur
import CornerGluing.FieldIrreducibility
import CornerGluing.CornerTransport
import CornerGluing.TransportFactors
import CornerGluing.ChildDescent
import CornerGluing.PeriodicHat
import CornerGluing.RowNormalization
import CornerGluing.GeometricCompositionMap
import CornerGluing.AlphaRowCandidate
import SkewCornerDescent.BetaReduction
import SkewCornerDescent.SourceMinimal

/-!
# Composition and corner data

Formalizes `shields-2026-skew-period-comparison.tex`, «Composition and corner data»
(`sec:scope`: `eq:modified-map`, `lem:cofactor`, `lem:finite-caps`, `thm:corner-transport`,
`lem:outer-minimal`, `prop:beta-reduction`) and the one-cell candidate lemma
`lem:alpha-row-candidate` of «Discrete-source entry and high identities» (`sec:recovered-entry`).

Each statement here is imported in the paper from `Shields2026SkewCornerDescent`; the
declarations below assemble it from the formalization of that companion, so nothing is carried
as a hypothesis.  The diagram, mark and Schur-function API is the corner-descent substrate
`CornerGluing`, identified with the gluing substrate `GluingCore` by `CornerGluing.GluingBridge`.

Sorry-free.
-/

namespace SkewPeriodComparison

open CornerGluing CornerGluing.MarkedInner MvPolynomial SkewCornerDescent.Matrix

/-! ### `lem:cofactor` -/

/-- **`lem:cofactor`, the corner expansion.**  For a connected skew diagram `Y`, the largest
generator of `s_Y` is `h_{N_Y}`, it occurs linearly with coefficient `(-1)^{r_Y - 1} s_{Y^-}`,
and the remainder lies in the integral span of the lower generators. -/
theorem cofactor_expansion {Y : Diagram} (hY : IsConnectedSkew Y) :
    ∃ L : ℕ+, (L : ℕ) = span Y ∧
      cellSchur (diagramInterior Y) hY.1.interior ≠ 0 ∧
      ∃ R ∈ supported ℤ {k : ℕ+ | k < L},
        cellSchur Y hY.1 = (-1) ^ ((Y.image Prod.fst).card - 1) * X L *
          cellSchur (diagramInterior Y) hY.1.interior + map (Int.castRingHom ℚ) R :=
  cellSchur_corner hY

/-- **`lem:cofactor`, the span.**  The generator span of a connected skew Schur function is its
content span `N_X`. -/
theorem cofactor_span {X : Diagram} (hX : IsConnectedSkew X) :
    polynomialSpan (cellSchur X hX.1) = span X :=
  polynomialSpan_cellSchur hX

/-- **`lem:cofactor`, primitivity.**  The integral skew Schur polynomial of every skew diagram
has unit content: an integer dividing every coefficient is a unit. -/
theorem cofactor_primitive (X : Diagram) (hs : IsSkew X) (a : ℤ)
    (ha : ∀ m, a ∣ (integralCellSchur X hs).coeff m) : IsUnit a :=
  integralCellSchur_primitive X hs a ha

/-- **`lem:cofactor`, irreducibility.**  A nonempty connected skew Schur polynomial stays
irreducible after reduction to any field. -/
theorem cofactor_irreducible {K : Type*} [Field K] (X : Diagram) (hX : IsConnectedSkew X) :
    Irreducible (map (Int.castRingHom K) (integralConnectedSchur X hX)) :=
  irreducible_integralConnectedSchur X hX

/-! ### `eq:modified-map` -/

/-- **`eq:modified-map`.**  The modified composition map `Φ_ω(h_j) = A^{j-1} b_j` sends `s_D`
to the complete signed normalizer `𝒩_D = ε_D A^{|D|-r_D} B^{|D|-c_D} Z^{|D|-N_D}` times
`s_{D ∘_ω E}`, with `Z` the middle cofactor `normalC`. -/
theorem modified_map {ω : MarkedInner} (h : ω.IsLegal) {D : Diagram} (hD : IsConnectedSkew D) :
    ∃ sign : ℕ, ω.modifiedCompositionMap h (cellSchur D hD.1) =
      (-1 : Lambda) ^ sign *
      (ω.normalA h ^ (D.card - (D.image Prod.fst).card) *
       ω.normalB h ^ (D.card - (D.image Prod.snd).card) *
       ω.normalC h ^ (D.card - span D) *
       cellSchur (ω.compose D) (h.connected_compose hD).1) :=
  h.modifiedCompositionMap_cellSchur hD

/-- The modified map on the generator `h_j` is `A^{j-1} b_j`, with `b_j = s_{(j) ∘_ω E}`. -/
theorem modified_map_generator {ω : MarkedInner} (h : ω.IsLegal) (j : ℕ+) :
    ω.modifiedCompositionMap h (MvPolynomial.X j) =
      ω.normalA h ^ ((j : ℕ) - 1) * ω.rowSchur h j := by
  simp [modifiedCompositionMap, modifiedGenerator]

/-! ### `lem:finite-caps` -/

/-- **`lem:finite-caps`, the hatted mark.**  For a nonempty mark the periodic hatted mark is the
union of the lower cap and the translated upper cap, `Ŵ = K₋ ∪ (K₊ - v)`. -/
theorem finite_caps_hat {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty) :
    ω.hatMark ω.W = (ω.lowerCap ∪ translate (-ω.v) ω.upperCap : Set (ℤ × ℤ)) :=
  h.hatMark_eq_caps hW

/-- **`lem:finite-caps`, the erosion.**  `E⁻` is the union of the lower cap, the eroded middle
and the upper cap. -/
theorem finite_caps_erosion {ω : MarkedInner} (h : ω.IsLegal) (hW : ω.W.Nonempty) :
    diagramInterior ω.E = ω.lowerCap ∪ diagramInterior ω.middle ∪ ω.upperCap :=
  h.interior_eq_caps hW

/-- **`lem:finite-caps`, the row cofactor.**  `κ(b_j) = Θ Z^j B^{j-1}` for every `j ≥ 1`,
including the empty mark. -/
theorem finite_caps_row {ω : MarkedInner} (h : ω.IsLegal) {j : ℕ} (hj : 1 ≤ j) :
    cellSchur (diagramInterior (ω.compose (horizontalRow j)))
        (h.isConnectedSkew_compose_horizontalRow_all hj).1.interior =
      ω.normalTheta h * ω.normalC h ^ j * ω.normalB h ^ (j - 1) :=
  h.interiorSchur_compose_row_normalization hj

/-- **`lem:finite-caps`, the span bounds.**  `sp A, sp B ≤ w`, `sp Θ ≤ max(0, w - 1)` and
`sp Z ≤ max(0, p - w - 2)`. -/
theorem finite_caps_spans {ω : MarkedInner} (h : ω.IsLegal) :
    (polynomialSpan (ω.normalA h) : ℤ) ≤ ω.width ∧
      (polynomialSpan (ω.normalB h) : ℤ) ≤ ω.width ∧
      (polynomialSpan (ω.normalTheta h) : ℤ) ≤ max 0 ((ω.width : ℤ) - 1) ∧
      (polynomialSpan (ω.normalC h) : ℤ) ≤ max 0 (ω.period - ω.width - 2) :=
  ⟨h.normal_mark_spans.1, h.normal_mark_spans.2, h.normalTheta_span_le, h.normalC_span_le⟩

/-! ### `thm:corner-transport` -/

/-- **`thm:corner-transport`, the product.**  The corner of `D ∘_ω E` is the transport scalar
`Θ A^{r_D - 1 - ρ} B^{c_D - 1 - χ} Z^{M - L}` times the product of the actual children
`s_{D_i ∘_ω E}` over the components `D_i` of `D⁻`. -/
theorem corner_transport {ω : MarkedInner} (h : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) :
    cellSchur (diagramInterior (ω.compose D)) (h.connected_compose hD).1.interior =
      ω.transportScalar h D * ω.childProduct h D hD.1 :=
  h.corner_transport hD hcard

/-- **`thm:corner-transport`, the exponents.**  The `A`- and `B`-exponents are nonnegative and
`M - L ≥ 2`. -/
theorem corner_transport_exponents {D : Diagram} (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) :
    ((diagramInterior D).image Prod.fst).card + 1 ≤ (D.image Prod.fst).card ∧
      ((diagramInterior D).image Prod.snd).card + 1 ≤ (D.image Prod.snd).card ∧
      span (diagramInterior D) + 2 ≤ span D :=
  IsLegal.corner_transport_exponents hD hcard

/-- **`thm:corner-transport`, the high factors.**  An irreducible factor of span at least `p`
divides the corner exactly when it is associated to a displayed child. -/
theorem corner_transport_high_factor {ω : MarkedInner} (h : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) {f : Lambda} (hf : Irreducible f)
    (hs : ω.period ≤ (polynomialSpan f : ℤ)) :
    f ∣ cellSchur (diagramInterior (ω.compose D)) (h.connected_compose hD).1.interior ↔
      ∃ C : {C // C ∈ edgeComponents (diagramInterior D)},
        Associated f (cellSchur (ω.compose C.1)
          (h.connected_compose (isConnectedSkew_component hD.1.interior C.2)).1) :=
  h.highSpan_factor_iff hD hcard hf hs

open scoped Classical in
/-- **`thm:corner-transport`, the multiplicities.**  A high irreducible factor occurs with
multiplicity equal to the number of children associated to it. -/
theorem corner_transport_multiplicity {ω : MarkedInner} (h : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) {f : Lambda} (hf : Irreducible f)
    (hs : ω.period ≤ (polynomialSpan f : ℤ)) :
    emultiplicity f (cellSchur (diagramInterior (ω.compose D))
      (h.connected_compose hD).1.interior) =
      ∑ C ∈ (edgeComponents (diagramInterior D)).attach,
        if Associated f (cellSchur (ω.compose C.1)
          (h.connected_compose (isConnectedSkew_component hD.1.interior C.2)).1)
        then (1 : ℕ∞) else 0 :=
  h.highSpan_multiplicity_count hD hcard hf hs

/-- **`thm:corner-transport`, the child span.**  The child at a component `D_i` has span
`p N_{D_i} + w`. -/
theorem corner_transport_child_span {ω : MarkedInner} (h : ω.IsLegal) {C : Diagram}
    (hC : IsConnectedSkew C) :
    (span (ω.compose C) : ℤ) = (span C : ℤ) * ω.period + ω.width :=
  span_compose hC h

/-- **`thm:corner-transport`, the area.**  Every proper child has smaller area than the
parent. -/
theorem corner_transport_child_card {ω : MarkedInner} (h : ω.IsLegal) {D C : Diagram}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) (hC : C ∈ edgeComponents (diagramInterior D)) :
    (ω.compose C).card < (ω.compose D).card :=
  h.child_card_descent hD hcard hC

/-! ### `lem:alpha-row-candidate` -/

/-- **`lem:alpha-row-candidate`.**  In the one-cell case, with equal parent spans and corners and
`s_E = s_U`, the smaller-period outer has a discrete interior with exactly `t = |D⁻|` cells, all its
row gaps are one, and `sp κ(f) < u`, `sp B_η < u`.  No landing or source minimum is used. -/
theorem alpha_row_candidate {ω η : MarkedInner} {D R : Diagram}
    (hω : ω.IsLegal) (hη : η.IsLegal) (hD : IsConnectedSkew D) (hR : IsConnectedSkew R)
    (hDcard : 2 ≤ D.card) (hRcard : 2 ≤ R.card) (hp : η.period < ω.period)
    (hd : HasDiscreteInterior D) (hparent : span (ω.compose D) = span (η.compose R))
    (hk : cellSchur (diagramInterior (ω.compose D)) (hω.connected_compose hD).1.interior =
      cellSchur (diagramInterior (η.compose R)) (hη.connected_compose hR).1.interior)
    (hi : cellSchur ω.E hω.1.1.1 = cellSchur η.E hη.1.1.1) :
    HasDiscreteInterior R ∧
      (diagramInterior R).card = (diagramInterior D).card ∧
      (∀ (n : ℕ) (P : Profile n) (v : ℤ × ℤ), R = translate v P.cells →
        ∀ i, P.g i = 1) ∧
      polynomialSpan (cellSchur (diagramInterior η.E) hη.1.1.1.interior) < η.width ∧
      polynomialSpan (η.normalB hη) < η.width :=
  hω.alpha_row_candidate hη hD hR hDcard hRcard hp hd hparent hk hi

end SkewPeriodComparison

namespace GluingCore

/-! ### `lem:outer-minimal` and `prop:beta-reduction` -/

/-- **`lem:outer-minimal`.**  A source-minimal chart with nonline inner stays source-minimal
under every proper connected outer, and its period divides every proper period of each
resulting parent. -/
theorem outer_minimal {χ : Chart} (hχ : χ.IsSourceMinimal χ.parent) (hnl : ¬ LineInner χ.ω)
    {V : Diagram} (hV : IsConnectedSkew V) (hVcard : 2 ≤ V.card) :
    (⟨V, χ.ω⟩ : Chart).IsSourceMinimal (χ.ω.compose V) ∧
      ∀ ψ : Chart, ψ.IsProperLegal → ψ.IsChartOf (χ.ω.compose V) → χ.period ∣ ψ.period :=
  ⟨hχ.outer_independent hnl hV hVcard,
    fun _ hψ cψ => hχ.outer_period_dvd hnl hV hVcard hψ cψ⟩

/-- **`prop:beta-reduction`, the extraction.**  For source-minimal nonline charts with equal
functions, `p > q` and nonempty discrete `D⁻`, there is an actual component `V ⊂ C⁻` with
`s_E = s_{V ∘_η U}` and `p + w = m q + u`, `m = N_V`.  At `m = 1`, `s_E = s_U` and `q < p < 2q`;
at `m ≥ 2` the child chart is proper and source-minimal and has area `|E| < |F|`.  No lower
package is consumed. -/
theorem beta_reduction {χ ψ : Chart}
    (hχ : χ.IsSourceMinimal χ.parent) (hψ : ψ.IsSourceMinimal ψ.parent)
    (hs : cellSchur χ.parent = cellSchur ψ.parent) (hlt : ψ.period < χ.period)
    (hnl : ¬ LineInner ψ.ω) (hd : CornerGluing.HasDiscreteInterior χ.D)
    (hne : (CornerGluing.diagramInterior χ.D).Nonempty) :
    ∃ V : Diagram, V ∈ edgeComponents (CornerGluing.diagramInterior ψ.D) ∧
      IsConnectedSkew V ∧ cellSchur χ.ω.E = cellSchur (ψ.ω.compose V) ∧
      χ.period + χ.ω.width = (span V : ℤ) * ψ.period + ψ.ω.width ∧
      ((span V = 1 → cellSchur χ.ω.E = cellSchur ψ.ω.E ∧
          ψ.period < χ.period ∧ χ.period < 2 * ψ.period) ∧
        (2 ≤ span V → (⟨V, ψ.ω⟩ : Chart).IsSourceMinimal (ψ.ω.compose V) ∧
          (ψ.ω.compose V).card = χ.ω.E.card ∧ χ.ω.E.card < χ.parent.card)) :=
  hχ.beta_reduction hψ hs hlt hnl hd hne

end GluingCore
