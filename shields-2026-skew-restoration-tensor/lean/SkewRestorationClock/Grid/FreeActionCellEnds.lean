/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCellEnds.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionCellComp
import SkewRestorationClock.Grid.FreeActionCellSwap
import SkewRestorationClock.Grid.FreeActionCellU
import SkewRestorationClock.Grid.FreeActionTermKinds
import SkewRestorationClock.Grid.FreeActionChartAssembly

/-!
# Ends of the strip chain at the head `a = 1`: a cell or a parent

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1`).

`EndDirAlong E ω₀ R₀ mv` is the strip-derivative property of an end `E` of the chain along a reference
strip `ω₀ ∘ R₀`: for every direction of `eq:lifts` with variation through `mv` the `Dir` predicate of
`E.C` holds on the test series `f°`.  `exists_end_kind` makes a `StripEnd` of the head `a = 1` with the
legal mark `ω`, an outer `D` and the row strip `R` of span `N`, with this property along every
reference strip of the same width whose `Γ` is gridded against that of `ω ∘ R`: a parent
(`1 < span D < N`) is an `EndData` (`exists_endData_row`, `endDir_child_gen`), a cell (`span D = 1`) is
`StripEnd.ofTerminalU'` over the unit relation of `cell_unit_rel`, whose only input is the smallness of the
terminal value of its board at the prime.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

variable {p a : ℕ} {fpr : Lambda}

/-- **The strip-derivative property of an end along a reference strip.** -/
def EndDirAlong (E : StripEnd fpr p a) (ω₀ : MarkedInner) (R₀ : Diagram) (mv : ℕ) : Prop :=
  ∀ (W : LambdaField⟦X⟧) (x : Fin (ω₀.width + 1) → LambdaField), rhoRow ω₀.width W ⬝ᵥ x = 0 →
    ∀ D : DerOn LambdaField,
      Direction fpr mv (a * p) x D (fcirc (jtSeries * gammaPair (ω₀.compose R₀)) W ω₀.width a p x) →
      E.C.Dir D (fcirc (jtSeries * gammaPair (ω₀.compose R₀)) W ω₀.width a p x)

/-- **A cell end of the head `a = 1`.** -/
theorem exists_cellEnd {N : ℕ} (hf : Prime fpr) {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf2 : 2 ≤ p) {D R : Diagram}
    (hD : IsConnectedSkew D) (hR : IsConnectedSkew R) (hspD : span D = a) (ha1 : a = 1)
    (hspR : span R = N) (hN : 2 ≤ N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hRX1 : wordX R 1 = 0) (Sp : ℕ+)
    (hSp : (Sp : ℕ) = Prof.span (cellProfile (ω.compose D)).2) (hSf : Sp ∈ fpr.vars)
    (hφ : FSmall fpr (coeff (Prof.span (cellProfile (ω.compose D)).2)
      (valueV (Prof.span (cellProfile (ω.compose D)).2) (bdL (ω.compose D)) jtSeries))) :
    ∃ E : StripEnd fpr p a, E.ω = ω ∧ E.A = D ∧ E.R = R ∧
      ∀ (Dd : DerOn LambdaField) (f : LambdaField⟦X⟧), LocDer fpr Dd →
        FSmall fpr (Dd (algebraMap Lambda LambdaField fpr)) →
        IsVariation Dd (N * p + ω.width) jtSeries f → (∀ l, l < a * p → coeff l f = 0) →
        E.C.Dir Dd f := by
  subst hspD
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph0
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hCA := hω.isConnectedSkew_compose hD
  have hCR := hω.isConnectedSkew_compose hR
  have hmA : Prof.span (cellProfile (ω.compose D)).2 = span D * p + ω.width := by
    rw [span_bd hCA, span_compose_nat hω hp hD]
  have hmR : Prof.span (cellProfile (ω.compose R)).2 = N * p + ω.width := by
    rw [span_bd hCR, span_compose_nat hω hp hR, hspR]
  have hcut : IsCut (bdL (ω.compose R)) (Prof.span (cellProfile (ω.compose D)).2 + 1) := by
    have := (strip_cuts hω hp hf2 hR hspR hRrow (a := 1) le_rfl (by omega)).2
    rwa [show 1 * p + (ω.width + 1) = Prof.span (cellProfile (ω.compose D)).2 + 1 by
      rw [hmA, ha1]; ring] at this
  obtain ⟨hSm, r', hrS, hdiff⟩ := cell_unit_rel hω hp hf2 hph0 hD hR ha1 hspR hN
    (hRrow 1 le_rfl (by omega)) hRX1 hcut
  refine ⟨StripEnd.ofTerminalU' hf hω hp hf2 hph0 hD hR hspR hRrow (by omega) (by omega) Sp hSp hSf
    hcut hSm hrS hdiff hφ, rfl, rfl, rfl, ?_⟩
  intro Dd f h1 h2 h3 h4
  refine ⟨h1, h2, ?_, h4⟩
  rw [hmR]; exact h3

/-- **A parent end of the head `a = 1`.** -/
theorem exists_parentEnd {N : ℕ} (hf : Prime fpr) {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf2 : 2 ≤ p) {D R : Diagram} (hD : IsConnectedSkew D)
    (hR : IsConnectedSkew R) (hspR : span R = N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (h1D : 1 < span D) (hDN : span D < N) :
    ∃ E : StripEnd fpr p 1, E.ω = ω ∧ E.A = D ∧ E.R = R ∧
      ∀ (ω₀ : MarkedInner) (R₀ : Diagram) (mv : ℕ), ω.width = ω₀.width →
        GriddedBelow p (N * p + ω.width + 1)
          (gammaPair (ω.compose R) * (gammaPair (ω₀.compose R₀))⁻¹) →
        N * p + ω.width ≤ mv → EndDirAlong E ω₀ R₀ mv := by
  obtain ⟨E', hω', hA', hR', hN'⟩ := exists_endData_row (p := p) (a := 1) (N := N) hω hp hf2 hD hR
    hspR hRrow hDN le_rfl h1D
  refine ⟨StripEnd.ofChild hf (Sum.inl E'), hω', hA', hR', ?_⟩
  intro ω₀ R₀ mv hwK hgrid hm W x hx Dd hdir
  obtain ⟨-, -, hv, -, -⟩ := hdir
  have hs := span_strip_eq E'
  have hwK' : E'.ω.width = ω₀.width := by rw [hω']; exact hwK
  have hgrid' : GriddedBelow p (E'.N * p + E'.ω.width + 1)
      (gammaPair (E'.ω.compose E'.R) * (gammaPair (ω₀.compose R₀))⁻¹) := by
    rw [hω', hR', hN']; exact hgrid
  have hm' : E'.N * p + E'.ω.width ≤ mv := by rw [hω', hN']; exact hm
  exact endDir_child_gen E' ω₀ R₀ x hx hwK' hgrid' (isVariation_mono hv (by rw [hs]; exact hm'))

/-- **An end of the head `a = 1`, a cell or a parent, by the span of its outer.**  The terminal value
of a cell is the input `hcellH`. -/
theorem exists_end_kind {N : ℕ} (hf : Prime fpr) {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf2 : 2 ≤ p) {D R : Diagram}
    (hD : IsConnectedSkew D) (hR : IsConnectedSkew R) (hspR : span R = N) (hN : 2 ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hRX1 : wordX R 1 = 0)
    (h1D : 1 ≤ span D) (hDN : span D < N)
    (hcellH : span D = 1 → ∃ Sp : ℕ+, (Sp : ℕ) = Prof.span (cellProfile (ω.compose D)).2 ∧
      Sp ∈ fpr.vars ∧ FSmall fpr (coeff (Prof.span (cellProfile (ω.compose D)).2)
        (valueV (Prof.span (cellProfile (ω.compose D)).2) (bdL (ω.compose D)) jtSeries))) :
    ∃ E : StripEnd fpr p 1, E.ω = ω ∧ E.A = D ∧ E.R = R ∧
      ∀ (ω₀ : MarkedInner) (R₀ : Diagram) (mv : ℕ), ω.width = ω₀.width →
        GriddedBelow p (N * p + ω.width + 1)
          (gammaPair (ω.compose R) * (gammaPair (ω₀.compose R₀))⁻¹) →
        N * p + ω.width ≤ mv → EndDirAlong E ω₀ R₀ mv := by
  by_cases h1 : span D = 1
  · obtain ⟨Sp, hSp, hSf, hφ⟩ := hcellH h1
    obtain ⟨E, hEω, hEA, hER, hdir⟩ := exists_cellEnd (a := 1) hf hω hp hf2 hD hR h1 rfl hspR
      hN hRrow hRX1 Sp hSp hSf hφ
    refine ⟨E, hEω, hEA, hER, ?_⟩
    intro ω₀ R₀ mv _ _ hm W x _ Dd hdir'
    obtain ⟨l1, l2, l3, l4, -⟩ := hdir'
    exact hdir Dd _ l1 l2 (isVariation_mono l3 hm) l4
  · exact exists_parentEnd hf hω hp hf2 hD hR hspR hRrow (by omega) hDN

end SkewRestorationClock.Grid
