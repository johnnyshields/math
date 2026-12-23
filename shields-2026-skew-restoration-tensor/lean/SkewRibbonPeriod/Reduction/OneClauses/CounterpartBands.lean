-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/OneClauses/CounterpartBands.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/OneClauses/CounterpartBands.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/OneClauses/CounterpartBands.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.OneClauses.CoinHeights
import SkewRibbonPeriod.Reduction.One.LinePrimeProof

/-!
# The distinct counterpart of the one-coincident source

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:one-coincident-entry`, `lem:coincident-width`): "Each marked band is one actual connected
span-`u` component on both sides" and "On the wide row side its indicator word has period `a`".

`coin_counterpart_parts` builds, from the hypotheses of `CoinBandHyp` and nondivision of the two
periods, a transport `T` of the counterpart parent `Q`, Schur-equal to the source, with `𝒫(g, u)`
and one span-`u` component per internal band.  The remaining clause is the shift of `T` by its
period vector on the contents `[u, (L - B) g)` (`CoincidentCounterpartShift`), from which the
`B`-periodicity of its class positions follows (`coincidentCounterpartBands_of_shift`).

**Differs from the paper's route.**  `CoincidentCounterpartBands` as stated carries no
nondivision hypothesis; `A, B ≥ 2` is not a consequence of `CoinBandHyp`, and the consumer
(`coin_side_line`) has both nondivision hypotheses in hand, so the corrected statement
`CoincidentCounterpartBandsND` adds them.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- `CoincidentCounterpartBands` with the nondivision of the two periods available to the consumer. -/
def CoincidentCounterpartBandsND : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ}, CoinBandHyp c P Q S κ ρ χS A B g →
      ¬ κ.period ∣ ρ.period → ¬ ρ.period ∣ κ.period →
      ∃ T : Diagram, cellSchur T = cellSchur S ∧ HasPHeights T g κ.ω.width ∧
        (∀ i, 0 < i → i < span κ.D * A →
          ∃ C, bandComponents T g κ.ω.width i = {C} ∧ span C = κ.ω.width) ∧
        ∀ φ : Lambda, PeriodicCuts B (span κ.D * A) (classCuts T g κ.ω.width (span κ.D * A) φ)

/-- **The shift of the counterpart.**  A transport `T` of the counterpart parent with the Schur
function of the source and `𝒫(g, u)` is invariant under a vector of content `B g` on the contents
`[c₀ + u, c₀ + (L - B) g)` (`lem:one-coincident-entry`, "The row coding has only the initial `t`
correction and terminal `M a g + s = L g + t` correction.  Both are outside the internal marked
bands"). -/
def CoincidentCounterpartShift : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ}, CoinBandHyp c P Q S κ ρ χS A B g →
      ¬ κ.period ∣ ρ.period → ¬ ρ.period ∣ κ.period →
      ∀ {T : Diagram}, IsTransportOf T Q → cellSchur T = cellSchur S →
        HasPHeights T g κ.ω.width →
        ShiftOn T (B * g) κ.ω.width ((span κ.D * A - B) * g)

/-- The counterpart transport, off its period vector: `𝒫(g, u)` and one span-`u` component per
internal band. -/
theorem coin_counterpart_parts {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {P Q S : Diagram} {κ ρ χS : Chart} {A B g : ℕ}
    (hyp : CoinBandHyp c P Q S κ ρ χS A B g) (hnd1 : ¬ κ.period ∣ ρ.period)
    (hnd2 : ¬ ρ.period ∣ κ.period) :
    ∃ T : Diagram, IsTransportOf T Q ∧ cellSchur T = cellSchur S ∧ HasPHeights T g κ.ω.width ∧
      ∀ i, 0 < i → i < span κ.D * A →
        ∃ C, bandComponents T g κ.ω.width i = {C} ∧ span C = κ.ω.width := by
  obtain ⟨hside, hk, hk', hSP, hSD, cf, hA, hB, hcop, hug, hPS, hspS⟩ := hyp
  obtain ⟨hκ, hρ, hPn, hs⟩ := twoSide_data c hside
  obtain ⟨A', B', g', hA', hB', hA2, hB2, hcop', hu2, hug', hPS', hspS', hph, heq, -, -⟩ :=
    coin_frame_arith c.joint hκ hρ hPn hs (by rw [hk']; decide) hnd1 hnd2 hSP cf
  have e1 : A * g = A' * g' := by exact_mod_cast hA.symm.trans hA'
  have e2 : B * g = B' * g' := by exact_mod_cast hB.symm.trans hB'
  have hgg : g = g' := by
    have := congrArg₂ Nat.gcd e1 e2
    rwa [Nat.gcd_mul_right, Nat.gcd_mul_right, hcop, hcop', one_mul, one_mul] at this
  subst hgg
  have hg : 0 < g := by omega
  have hAA : A = A' := Nat.eq_of_mul_eq_mul_right hg e1
  have hBB : B = B' := Nat.eq_of_mul_eq_mul_right hg e2
  subst hAA hBB
  set u := κ.ω.width with hu
  have hPc : IsConnectedSkew P := connected_of_isChartOf hκ.1 hκ.2.1
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ.1 hρ.2.1
  have hspQ : span Q = span κ.D * A * g + u := by
    rw [← span_eq_of_cellSchur_eq hPc hQc hs, ← span_of_transport hSP, hspS]
  -- the counterpart outer is a ribbon
  have hI : interior ρ.D = ∅ := by
    obtain ⟨hL, -⟩ := counterpart_lowCorners hPS hug hSP hPc hρ.1 hρ.2.1 hs
    refine outer_ribbon_of_lowCorner hρ.1.2.2.2 hρ.1.1 hρ.1.2.1 ?_ hL
    have hp : ρ.ω.period = ((B * g : ℕ) : ℤ) := hB
    rw [hp]; push_cast; nlinarith
  have hcf : CoinFrame S χS ((A * g : ℕ) : ℤ) u (span κ.D) := by
    rw [← hA]; exact cf
  have hm2 : 2 ≤ span κ.D := two_le_span_of_two_le_card hκ.1.1 hκ.1.2.1
  obtain ⟨hHQ, hBQ⟩ := heights_of_coinFrame_two linePrimeHeights c.joint hcf hA2 hB2 hcop hu2
    hug hm2 hph.1 hspS hSP hPc hPn hρ.1 hρ.2.1 hs hB hI
  -- a transport of `Q` with the Schur function of the source
  obtain ⟨T, hTQ, hTS⟩ : ∃ T : Diagram, IsTransportOf T Q ∧ cellSchur T = cellSchur S := by
    rcases cellSchur_of_transport hSP with h2 | h2
    · exact ⟨translate 0 Q, ⟨0, Or.inl rfl⟩, by rw [cellSchur_translate, h2, hs]⟩
    · refine ⟨translate 0 (antitranspose Q), ⟨0, Or.inr rfl⟩, ?_⟩
      rw [cellSchur_translate, cellSchur_antitranspose, h2, hs]
  have hHT : HasPHeights T g u := hHQ.of_transport hTQ
  have hspTQ : span T = span Q := span_of_transport hTQ
  have hLT : span T / g = span κ.D * A := by rw [hspTQ, hspQ, span_div hug]
  refine ⟨T, hTQ, hTS, hHT, fun i hi0 hiL => ?_⟩
  have hTB := hBQ.of_transport hQc hug.le hTQ
  refine band_single_of_heights hHT hLT hu2 (fun i' a h1 h2 hau => ?_) hi0 hiL
  exact hTB i' a h1 (by rw [hLT]; exact h2) hau

/-- **`CoincidentCounterpartBandsND`** from the shift of the counterpart. -/
theorem coincidentCounterpartBands_of_shift (hsh : CoincidentCounterpartShift) :
    CoincidentCounterpartBandsND := by
  intro n F H χ χ' c P Q S κ ρ χS A B g hyp hnd1 hnd2
  obtain ⟨T, hTQ, hTS, hHT, hone⟩ := coin_counterpart_parts c hyp hnd1 hnd2
  refine ⟨T, hTS, hHT, hone, fun φ i hi hiB => ?_⟩
  obtain ⟨v, hv, hw⟩ := hsh c hyp hnd1 hnd2 hTQ hTS hHT
  have hug : κ.ω.width < g := hyp.2.2.2.2.2.2.2.2.2.1
  have hg : 0 < g := by omega
  have hN1 : κ.ω.width + 1 ≤ i * g := by nlinarith
  have hN2 : i * g + κ.ω.width < (span κ.D * A - B) * g := by
    have : (i + 1) * g ≤ (span κ.D * A - B) * g := Nat.mul_le_mul_right g (by omega)
    nlinarith
  have hZ1 : ((κ.ω.width : ℕ) : ℤ) + 1 ≤ ((i * g : ℕ) : ℤ) := by exact_mod_cast hN1
  have hZ2 : ((i * g : ℕ) : ℤ) + ((κ.ω.width : ℕ) : ℤ) < (((span κ.D * A - B) * g : ℕ) : ℤ) := by
    exact_mod_cast hN2
  refine classCuts_iff_of_window hi hiB hv (fun y h1 h2 => hw y ?_ ?_) φ
  · omega
  · omega

end SkewRibbonPeriod
