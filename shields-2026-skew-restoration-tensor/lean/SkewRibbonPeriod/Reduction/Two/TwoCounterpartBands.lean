-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Two/TwoCounterpartBands.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Two/TwoCounterpartBands.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Two/TwoCounterpartBands.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.Two.TwoClassPeriodic
import SkewRibbonPeriod.Reduction.CounterpartShiftTwo

/-!
# The two-coincident counterpart: heights, components, and class positions off its seams

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`lem:coincident-width`, `lem:mark-pair`, `eq:two-coincident-counts`): "If the distinguished side's
actual outer is a ribbon, both original parents have `𝒫(g, u)`" and "Each such band is
consequently one connected actual proper component `B_i` of span `u`."

`two_counterpart_parts` builds, from the hypotheses of `TwoBandHyp` alone (no row outer), a
transport `T` of the counterpart parent `Q`, Schur-equal to the source, with `𝒫(g, u)`, one
span-`u` component per internal band, and class positions `B`-periodic off the multiples of `B`.
The remaining clause of `TwoCounterpartBands` is `TwoCounterpartSeamPeriodic`, the `B`-periodicity
at the counterpart's own seams; `twoCounterpartBands_of` assembles the two.

**Differs from the paper's route.**  `counterpart_parts_coin` takes a `CoincidentSource`, whose
frame has a row outer; here the source outer is only a ribbon (`CoinFrame`), so the scalars the
height argument consumes (`2 ≤ A, B`, `2 ≤ u`, the span of the source) come from `coin_frame_arith`.

Conditional on the cited ribbon classification only through `TwoBandHyp`.  Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Finset

/-- The side data of a two-coincident comparison. -/
theorem twoSide_data {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {P Q : Diagram} {κ ρ : Chart}
    (hside : (κ = χ ∧ ρ = χ' ∧ P = F ∧ Q = H) ∨ (κ = χ' ∧ ρ = χ ∧ P = H ∧ Q = F)) :
    κ.IsSourceMinimal P ∧ ρ.IsSourceMinimal Q ∧ P.card = n ∧ cellSchur P = cellSchur Q := by
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  rcases hside with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨c.minF, c.minH, c.area, c.schur⟩
  · exact ⟨c.minH, c.minF, hHn, c.schur.symm⟩

/-- A diagram invariant, on the contents of the band `i`, under a vector of content `P`, as a
`ShiftOn`. -/
theorem shiftOn_band {X : Diagram} {P g u i : ℕ} (hi : 0 < i) (hg : 0 < g)
    (h : ∃ v : ℤ × ℤ, content v = (P : ℤ) ∧ ∀ y : ℤ × ℤ,
      minContent X + ((i * g : ℕ) : ℤ) - 1 ≤ content y →
      content y ≤ minContent X + ((i * g : ℕ) : ℤ) + u → (y ∈ X ↔ y + v ∈ X)) :
    ShiftOn X P (i * g - 1) (i * g + u + 1) := by
  obtain ⟨v, hv, hm⟩ := h
  have hig : 1 ≤ i * g := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  refine ⟨v, hv, fun y h1 h2 => hm y ?_ ?_⟩
  · push_cast [Nat.cast_sub hig] at h1; push_cast; linarith
  · push_cast at h2 ⊢; linarith

/-- Heights pass to a transport. -/
theorem hasPHeights_transport {Q T : Diagram} {g u : ℕ} (hQc : IsConnectedSkew Q)
    (hHQ : HasPHeights Q g u) (hTQ : IsTransportOf T Q) : HasPHeights T g u := by
  have hspTQ : span T = span Q := span_of_transport hTQ
  have hhtT : ∀ x : ℕ, x < span Q →
      SkewGluing.height T (minContent T + x) = SkewGluing.height Q (minContent Q + x) := by
    intro x hx
    obtain ⟨t, rfl | rfl⟩ := hTQ
    · exact height_translate_at hQc t hx
    · have hQa := isConnectedSkew_antitranspose hQc
      rw [height_translate_at hQa t (by rw [span_antitranspose]; exact hx),
        height_antitranspose_at hQc hx]
  have hTc : IsConnectedSkew T := by
    obtain ⟨t, rfl | rfl⟩ := hTQ
    · exact isConnectedSkew_translate t hQc
    · exact isConnectedSkew_translate t (isConnectedSkew_antitranspose hQc)
  exact hHQ.of_heights hTc hspTQ (fun x hx => hhtT x hx)

/-- **The two-coincident counterpart**, off its seams: a transport `T` of `Q`, Schur-equal to the
source, with `𝒫(g, u)`, one span-`u` component per internal band, and class positions
`B`-periodic away from the multiples of `B`. -/
theorem two_counterpart_parts {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {P Q S : Diagram} {κ ρ χS : Chart} {A B g : ℕ} (hyp : TwoBandHyp c P Q S κ ρ χS A B g) :
    ∃ T : Diagram, IsTransportOf T Q ∧ cellSchur T = cellSchur S ∧ HasPHeights T g κ.ω.width ∧
      (∀ i, 0 < i → i < span κ.D * A →
        ∃ C, bandComponents T g κ.ω.width i = {C} ∧ span C = κ.ω.width) ∧
      ∀ φ : Lambda, ∀ i, 0 < i → i + B < span κ.D * A → i % B ≠ 0 →
        (i ∈ classCuts T g κ.ω.width (span κ.D * A) φ ↔
          i + B ∈ classCuts T g κ.ω.width (span κ.D * A) φ) := by
  obtain ⟨hside, hk, hk', hSP, hSD, cf, hA, hB, hcop, hug, hPS, hspS, hnd1, hnd2⟩ := hyp
  obtain ⟨hκ, hρ, hPn, hs⟩ := twoSide_data c hside
  obtain ⟨A', B', g', hA', hB', hA2, hB2, hcop', hu2, hug', hPS', hspS', -, heq, -, hcc⟩ :=
    coin_frame_arith c.joint hκ hρ hPn hs (by rw [hk']; decide) hnd1 hnd2 hSP cf
  -- the scalars of the frame are the given ones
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
  have hwu : ρ.ω.width = u := hcc hk'
  have hPc : IsConnectedSkew P := connected_of_isChartOf hκ.1 hκ.2.1
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ.1 hρ.2.1
  have hQn : Q.card = n := by
    rw [← hPn]; exact card_eq_of_cellSchur_eq hPc hQc.1 hs.symm
  have hspQ : span Q = span κ.D * A * g + u := by
    rw [← span_eq_of_cellSchur_eq hPc hQc hs, ← span_of_transport hSP, hspS]
  -- the counterpart outer is a ribbon
  have hI : interior ρ.D = ∅ := by
    obtain ⟨hL, -⟩ := counterpart_lowCorners hPS hug hSP hPc hρ.1 hρ.2.1 hs
    refine outer_ribbon_of_lowCorner hρ.1.2.2.2 hρ.1.1 hρ.1.2.1 ?_ hL
    have hp : ρ.ω.period = ((B * g : ℕ) : ℤ) := hB
    rw [hp]; push_cast; nlinarith
  -- `𝒫(g, u)` on `Q`
  have hdvd : ∃ D₀ : ℕ, D₀ ∣ g ∧ ZeroOffsetChain (coreDiagram Q) D₀ u := by
    obtain ⟨D₀, d1, d2, hz⟩ := coreChain_of_coin c.joint hρ.1 hρ.2.1 hk' hI hQn hκ.1 hκ.2.1 hs.symm
      hnd2 hnd1
    rw [hB] at d1
    rw [hA] at d2
    refine ⟨D₀, ?_, by rw [hwu] at hz; exact hz⟩
    have e1 : D₀ ∣ B * g := Int.natCast_dvd_natCast.mp d1
    have e2 : D₀ ∣ A * g := Int.natCast_dvd_natCast.mp d2
    have e3 := Nat.dvd_gcd e2 e1
    rwa [Nat.gcd_mul_right, hcop, one_mul] at e3
  obtain ⟨D₀, hD₀, hz⟩ := hdvd
  have hHQ : HasPHeights Q g u := hasPHeights_of_core_chain hQc hz hD₀ hg hug hspQ
  -- the case-(a) frame of the counterpart
  obtain ⟨S', χ'', hS'Q, hD'', cf'⟩ := coin_ribbon_frame hρ hk' hI
  -- a transport of it with the Schur function of the source
  obtain ⟨T, hTS', hTS⟩ : ∃ T : Diagram, IsTransportOf T S' ∧ cellSchur T = cellSchur S := by
    have h1 := cellSchur_of_transport hS'Q
    have h2 := cellSchur_of_transport hSP
    by_cases hTe : cellSchur S' = cellSchur S
    · exact ⟨S', ⟨0, Or.inl (SkewGluing.translate_zero).symm⟩, hTe⟩
    · refine ⟨translate 0 (antitranspose S'), ⟨0, Or.inr rfl⟩, ?_⟩
      rw [cellSchur_translate, cellSchur_antitranspose]
      rw [← hs] at h1
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hTe
      · rw [h1, h2]
      · rw [h1, h2, schurInvolution_involutive]
      · exact absurd (h1.trans h2.symm) hTe
  have hTQ : IsTransportOf T Q := isTransportOf_trans hTS' hS'Q
  have hHT : HasPHeights T g u := hasPHeights_transport hQc hHQ hTQ
  have hspTQ : span T = span Q := span_of_transport hTQ
  have hm2 : 2 ≤ span κ.D := two_le_span_of_two_le_card hκ.1.1 hκ.1.2.1
  have hj2 : 2 ≤ span ρ.D := two_le_span_of_two_le_card hρ.1.1 hρ.1.2.1
  have hL : span κ.D * A = span ρ.D * B := by
    have : span κ.D * A * g = span ρ.D * B * g := by omega
    exact Nat.eq_of_mul_eq_mul_right hg this
  have hBL : B < span κ.D * A := by rw [hL]; nlinarith
  have hLQ : span Q / g = span κ.D * A := by rw [hspQ, span_div hug]
  have hLT : span T / g = span κ.D * A := by rw [hspTQ, hLQ]
  have hpB : ρ.ω.period.toNat = B * g := by
    have : ρ.ω.period = ((B * g : ℕ) : ℤ) := hB
    rw [this, Int.toNat_natCast]
  have hB1 : 1 ≤ B := by omega
  refine ⟨T, hTQ, hTS, hHT, fun i hi0 hiL => ?_, fun φ i hi hiB hm => ?_⟩
  · refine band_single_of_heights hHT hLT hu2 (fun i' a h1 h2 hau => ?_) hi0 hiL
    have hlt : i' * g + a < span Q := by
      rw [hspQ]; have : i' * g < span κ.D * A * g := Nat.mul_lt_mul_of_pos_right h2 hg; omega
    have hht : SkewGluing.height T (minContent T + ((i' * g + a : ℕ) : ℤ)) =
        SkewGluing.height Q (minContent Q + ((i' * g + a : ℕ) : ℤ)) := by
      obtain ⟨t, rfl | rfl⟩ := hTQ
      · exact height_translate_at hQc t hlt
      · have hQa := isConnectedSkew_antitranspose hQc
        rw [height_translate_at hQa t (by rw [span_antitranspose]; exact hlt),
          height_antitranspose_at hQc hlt]
    rw [hht]
    have h0 := coin_block_two hρ.1 hk' hρ.2.1 (a := a) (by rw [hwu]; exact hau)
      (by rw [hpB, hspQ]
          have : B * g < span κ.D * A * g := Nat.mul_lt_mul_of_pos_right hBL hg
          omega)
    rw [hpB] at h0
    rcases le_total i' B with h | h
    · rw [band_height_eq hHQ hLQ hug (by omega) h1 h hBL] at h0; exact h0
    · rw [band_height_eq hHQ hLQ hug (by omega) hB1 h h2]; exact h0
  · -- `B`-periodicity off the multiples of `B`, from the frame `S'` and then the transport
    have hcf : CoinFrame S' χ'' ((B * g : ℕ) : ℤ) u (span χ''.D) := by
      rw [hD'', ← hB, ← hwu]; exact cf'
    obtain ⟨v, hv, hw⟩ := coinFrame_window_shift hcf (by omega) (by rw [hD'', ← hL]; exact hiB) hm
    have hS'c : S'.Nonempty := by
      obtain ⟨t, rfl | rfl⟩ := hS'Q
      · exact (isConnectedSkew_translate t hQc).2.1
      · exact (isConnectedSkew_translate t (isConnectedSkew_antitranspose hQc)).2.1
    have hsh := (shiftOn_band (i := i) hi hg ⟨v, hv, hw⟩).of_transport hS'c hTS'
    obtain ⟨v', hv', hw'⟩ := hsh
    have hig : 1 ≤ i * g := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    exact classCuts_iff_of_window hi hiB hv' (fun y h1 h2 => hw' y
      (by push_cast [Nat.cast_sub hig] at h1 ⊢; linarith) (by push_cast at h2 ⊢; linarith)) φ

/-- **The `B`-periodicity of the counterpart class positions at the counterpart's own seams**, a
named input: for a transport `T` of `Q` with `𝒫(g, u)` and the Schur function of the source, the
positions of a class at the multiples of `B` agree with the positions `B` later
(`lem:mark-pair`, "the original seam assignment gives literal charts through ... `B₀`-cell ribbon
natives"). -/
def TwoCounterpartSeamPeriodic : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {P Q S : Diagram}
    {κ ρ χS : Chart} {A B g : ℕ}, TwoBandHyp c P Q S κ ρ χS A B g →
      ∀ {T : Diagram}, IsTransportOf T Q → cellSchur T = cellSchur S →
        HasPHeights T g κ.ω.width → ∀ φ : Lambda, ∀ i, 0 < i → i + B < span κ.D * A →
          i % B = 0 → (i ∈ classCuts T g κ.ω.width (span κ.D * A) φ ↔
            i + B ∈ classCuts T g κ.ω.width (span κ.D * A) φ)

/-- **`TwoCounterpartBands`** from the seam periodicity of the counterpart. -/
theorem twoCounterpartBands_of (h : TwoCounterpartSeamPeriodic) : TwoCounterpartBands := by
  intro n F H χ χ' c P Q S κ ρ χS A B g hyp
  obtain ⟨T, hTQ, hTS, hHT, hone, hper⟩ := two_counterpart_parts c hyp
  refine ⟨T, hTS, hHT, hone, fun φ i hi hiB => ?_⟩
  by_cases hm : i % B = 0
  · exact h c hyp hTQ hTS hHT φ i hi hiB hm
  · exact hper φ i hi hiB hm

end SkewRibbonPeriod
