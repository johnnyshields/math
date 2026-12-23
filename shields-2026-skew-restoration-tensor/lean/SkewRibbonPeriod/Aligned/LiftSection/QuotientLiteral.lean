-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/QuotientLiteral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/QuotientLiteral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/QuotientLiteral.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.QuotientLists
import SkewRibbonPeriod.ClassQuotient.ClassQuotient

/-!
# The class quotient at an empty mark, read on the source lists

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`), with the induction of
`prop:class-quotient`.

Under the hypotheses of `prop:class-quotient` and an empty fine mark (`w_f = 0`, so the widths
satisfy `w_s = b q`), there is a connected `J` of span `k + b` such that the entries of the source
lists of `E` divisible by `q` are exactly `q` times the lists of `J` (`class_quotient_lists`).  The
recursion carries this list-level property rather than the Schur equality: a fresh minimum placed on
both parents has width at most that of the fine chart, so it is empty, the reassociated pieces are
empty, and `E` appears literally as a translate of the fresh factor composed with the quotient
parent, whose list property transfers through the empty composite by `residue_betaX_compose`.

**Differs from the paper's route.** The paper states the quotient as the identity
`E₀ = J₀ ∘_{η₀} U₀` of diagrams.  Only its consequence for the lists is carried, for the connected
`J` of the recursion itself, so the antitransposition of a reassociation is never tracked.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The conclusion of `prop:class-quotient` read on the source lists: a connected `J` of span
`k + b` whose lists are the residue class `0 mod q` of the lists of `E`, when the fine mark is
empty. -/
def QuotientLists (χ₁ χ₂ : Chart) (k b : ℕ) : Prop :=
  ∃ J : Diagram, IsConnectedSkew J ∧ span J = k + b ∧
    (χ₂.ω.width = 0 → ListQuot χ₁.ω.E χ₂.period J)

/-- The span of the coarse inner at an empty fine mark. -/
theorem QuotientHyp.span_E {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b)
    (h0 : χ₂.ω.width = 0) : (span χ₁.ω.E : ℤ) = (k + b) * χ₂.period := by
  have h1 : (span χ₁.ω.E : ℤ) = χ₁.period + χ₁.ω.width := H.proper₁.2.2.2.1.span_eq
  have h2 := H.period
  have h3 := H.width
  rw [h0] at h3
  unfold Chart.period at *
  push_cast at h3
  rw [h1, h2, h3]; ring

/-- Rotating the first chart preserves the list-level conclusion. -/
theorem QuotientLists.of_rotate {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b)
    (h : QuotientLists χ₁.rotate χ₂ k b) : QuotientLists χ₁ χ₂ k b := by
  obtain ⟨J, hJ, hs, hL⟩ := h
  refine ⟨rotate J, isConnectedSkew_rotate hJ, by rw [span_rotate, hs], fun h0 => ?_⟩
  have hE : IsConnectedSkew χ₁.ω.E := H.proper₁.2.2.2.1.1
  have := hL h0
  rw [Chart.rotate_ω, MarkedInner.rotate_E] at this
  refine listQuot_of_rotate hE hJ ?_ this
  rw [H.span_E h0, hs]; push_cast; ring

/-- The base case: a proper chart of `F` carrying the mark of the second chart. -/
theorem quotient_lists_direct {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b)
    {ψ : Chart} (hψ : ψ.IsProperLegal) (hc : ψ.IsChartOf χ₁.parent) (hω : ψ.ω = χ₂.ω) :
    QuotientLists χ₁ χ₂ k b := by
  have hq : 0 < χ₂.period := H.proper₂.2.2.2.period_pos
  have hψp : ψ.period = χ₂.period := by
    unfold Chart.period; rw [hω]
  have hlt : ψ.period < χ₁.period := by
    rw [H.period, hψp]
    have := H.hk
    nlinarith
  have hdvd : ψ.period ∣ χ₁.period := by
    rw [H.period, hψp]; exact ⟨k, by ring⟩
  obtain ⟨V, t, hV, hV2, hE, -, -⟩ := gluing_divisible hψ H.proper₁ hc ⟨0, (translate_zero).symm⟩
    hlt hdvd
  refine ⟨V, hV, ?_, fun h0 => ?_⟩
  · have hspE : (span χ₁.ω.E : ℤ) = χ₁.period + χ₁.ω.width := H.proper₁.2.2.2.1.span_eq
    have h1 : span χ₁.ω.E = span (χ₂.ω.compose V) := by
      rw [hE, span_translate, hω]
    have h2 := MarkedInner.span_compose hV H.proper₂.2.2.2
    have h3 : (span V : ℤ) * χ₂.period = (k + b) * χ₂.period := by
      have h4 : (span χ₁.ω.E : ℤ) = span (χ₂.ω.compose V) := by exact_mod_cast h1
      have h6 := H.period
      have h7 := H.width
      unfold Chart.period at *
      rw [h2] at h4
      nlinarith
    have h5 := mul_right_cancel₀ hq.ne' h3
    exact_mod_cast h5
  · have hηl : χ₂.ω.IsLegal := H.proper₂.2.2.2
    have hemp : χ₂.ω.IsLegalEmpty := ⟨hηl, (isEmptyMark_of_width hηl.1 h0).1⟩
    rw [hE, hω]
    exact listQuot_translate (hηl.isConnectedSkew_compose hV) t
      ⟨fun x => residue_betaX_compose hemp hV x, fun y => residue_betaY_compose hemp hV y⟩

/-- The recursive step: a fresh source-minimal chart `χ'` of the second parent, of smaller period,
is placed on both parents and the quotient parents satisfy the hypotheses at a smaller period. -/
theorem quotient_lists_recurse {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart} {k b : ℕ}
    (H : QuotientHyp n χ₁ χ₂ k b)
    (IH : ∀ (χ₁' χ₂' : Chart) (k' b' : ℕ), QuotientHyp n χ₁' χ₂' k' b' →
      χ₂'.period.toNat < χ₂.period.toNat → QuotientLists χ₁' χ₂' k' b')
    {ψ χ' : Chart} (hχ' : χ'.IsSourceMinimal χ₂.parent) (hψ : ψ.IsProperLegal)
    (hc : ψ.IsChartOf χ₁.parent) (hω : ψ.ω = χ'.ω)
    (hd : χ'.period.toNat ∣ χ₂.period.toNat) (hlt : χ'.period.toNat < χ₂.period.toNat) :
    QuotientLists χ₁ χ₂ k b := by
  have hζ : χ'.ω.IsLegal := hχ'.1.2.2.2
  have hd2 : 2 ≤ χ'.period.toNat := hχ'.1.two_le_period
  have hdZ : (χ'.period.toNat : ℤ) = χ'.period := hχ'.1.period_toNat
  have hqZ : (χ₂.period.toNat : ℤ) = χ₂.period := H.proper₂.period_toNat
  have hpZ : (χ₁.period.toNat : ℤ) = χ₁.period := H.proper₁.period_toNat
  have hq0 : 0 < χ₂.period := H.proper₂.2.2.2.period_pos
  have hdpos : 0 < χ'.period := by omega
  have hdvdq : χ'.period ∣ χ₂.period := by
    rw [← hdZ, ← hqZ]; exact Int.natCast_dvd_natCast.mpr hd
  have hdvdp : χ'.period ∣ χ₁.period := by
    rw [H.period]; exact Dvd.dvd.mul_left hdvdq _
  have hltq : χ'.period < χ₂.period := by
    rw [← hdZ, ← hqZ]; exact_mod_cast hlt
  have hltp : χ'.period < χ₁.period := by
    rw [H.period]; have := H.hk; nlinarith
  have hψp : ψ.period = χ'.period := by unfold Chart.period; rw [hω]
  -- fine charts on both parents
  obtain ⟨V₁, t₁, hV₁, hV₁2, hE₁, ⟨μ₁, γ₁, hR₁⟩, -⟩ :=
    gluing_divisible hψ H.proper₁ hc ⟨0, (translate_zero).symm⟩ (hψp ▸ hltp) (hψp ▸ hdvdp)
  obtain ⟨V₂, t₂, hV₂, hV₂2, hE₂, ⟨μ₂, γ₂, hR₂⟩, -⟩ :=
    gluing_divisible hχ'.1 H.proper₂ hχ'.2.1 ⟨0, (translate_zero).symm⟩ hltq hdvdq
  rw [hω] at hE₁ hR₁
  have hζ₁ : (χ'.ω.translate t₁).IsLegal := MarkedInner.isLegal_translate t₁ hζ
  have hζ₂ : (χ'.ω.translate t₂).IsLegal := MarkedInner.isLegal_translate t₂ hζ
  obtain ⟨pp₁, ww₁⟩ := IsReassociation.period_width hζ₁ H.proper₁.2.2.2 hR₁.legal hR₁
  obtain ⟨pp₂, ww₂⟩ := IsReassociation.period_width hζ₂ H.proper₂.2.2.2 hR₂.legal hR₂
  rw [MarkedInner.period_translate] at pp₁ pp₂
  rw [MarkedInner.period_translate, MarkedInner.width_translate] at ww₁ ww₂
  have hμ₁pos : 0 < μ₁.period := hR₁.legal.period_pos
  have hμ₂pos : 0 < μ₂.period := hR₂.legal.period_pos
  have hdZ' : χ'.ω.period = χ'.period := rfl
  have hper : μ₁.period = k * μ₂.period := by
    have h1 := H.period
    unfold Chart.period at h1 hdpos
    rw [pp₁, pp₂] at h1
    have : χ'.ω.period * μ₁.period = χ'.ω.period * (k * μ₂.period) := by linarith
    exact mul_left_cancel₀ hdpos.ne' this
  have hwid : (μ₁.width : ℤ) = b * μ₂.period + μ₂.width := by
    have h1 := H.width
    unfold Chart.period at h1 hdpos
    rw [ww₁, ww₂, pp₂] at h1
    have : χ'.ω.period * (μ₁.width : ℤ) = χ'.ω.period * (b * μ₂.period + μ₂.width) := by
      linarith
    exact mul_left_cancel₀ hdpos.ne' this
  -- the quotient outers and parents
  have hD₁ : IsConnectedSkew (γ₁ χ₁.D) := hR₁.connected_gamma H.proper₁.1
  have hD₂ : IsConnectedSkew (γ₂ χ₂.D) := hR₂.connected_gamma H.proper₂.1
  have hX : IsConnectedSkew (μ₁.compose (γ₁ χ₁.D)) := hR₁.legal.isConnectedSkew_compose hD₁
  have hY : IsConnectedSkew (μ₂.compose (γ₂ χ₂.D)) := hR₂.legal.isConnectedSkew_compose hD₂
  have hFeq : χ₁.parent = SkewGluing.translate t₁ (χ'.ω.compose (μ₁.compose (γ₁ χ₁.D))) := by
    change χ₁.ω.compose χ₁.D = _
    rw [hR₁.compose_eq _ H.proper₁.1, MarkedInner.compose_translate]
  have hHeq : χ₂.parent = SkewGluing.translate t₂ (χ'.ω.compose (μ₂.compose (γ₂ χ₂.D))) := by
    change χ₂.ω.compose χ₂.D = _
    rw [hR₂.compose_eq _ H.proper₂.1, MarkedInner.compose_translate]
  have hXY : cellSchur (μ₁.compose (γ₁ χ₁.D)) = cellSchur (μ₂.compose (γ₂ χ₂.D)) := by
    refine faithful hζ hX hY ?_
    have := H.schur
    rw [hFeq, hHeq, cellSchur_translate, cellSchur_translate] at this
    exact this
  -- the first quotient chart is proper and has smaller area
  have hX2 : 2 ≤ (μ₁.compose (γ₁ χ₁.D)).card := by
    have := MarkedInner.card_le_compose (μ := μ₁) hD₁.2.1
    rw [hR₁.inner] at this
    omega
  have hY2 : 2 ≤ (μ₂.compose (γ₂ χ₂.D)).card := by
    have := MarkedInner.card_le_compose (μ := μ₂) hD₂.2.1
    rw [hR₂.inner] at this
    omega
  have hbigX : Chart.IsProperLegal ⟨μ₁.compose (γ₁ χ₁.D), χ'.ω.translate t₁⟩ := by
    refine ⟨hX, hX2, ?_, hζ₁⟩
    change 2 ≤ (SkewGluing.translate t₁ χ'.ω.E).card
    rw [SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)]
    exact hχ'.1.2.2.1
  have harea : (μ₁.compose (γ₁ χ₁.D)).card < n := by
    have := (strict_area hbigX).2.1
    have hpar : (⟨μ₁.compose (γ₁ χ₁.D), χ'.ω.translate t₁⟩ : Chart).parent = χ₁.parent := by
      change (χ'.ω.translate t₁).compose (μ₁.compose (γ₁ χ₁.D)) = χ₁.ω.compose χ₁.D
      rw [hR₁.compose_eq _ H.proper₁.1]
    rw [hpar] at this
    have := H.area
    simp only at *
    omega
  have hproper₁ : Chart.IsProperLegal ⟨γ₁ χ₁.D, μ₁⟩ := by
    refine ⟨hD₁, ?_, ?_, hR₁.legal⟩
    · rw [gamma_card hR₁]; exact H.proper₁.2.1
    · change 2 ≤ μ₁.E.card
      rw [hR₁.inner]; exact hV₁2
  have hproper₂ : Chart.IsProperLegal ⟨γ₂ χ₂.D, μ₂⟩ := by
    refine ⟨hD₂, ?_, ?_, hR₂.legal⟩
    · rw [gamma_card hR₂]; exact H.proper₂.2.1
    · change 2 ≤ μ₂.E.card
      rw [hR₂.inner]; exact hV₂2
  have hnew : QuotientHyp n ⟨γ₁ χ₁.D, μ₁⟩ ⟨γ₂ χ₂.D, μ₂⟩ k b :=
    ⟨hproper₁, hproper₂, harea.le, hXY, fullFibers_of_below hJ hX harea, H.hk, hper, H.hb, hwid⟩
  have hsmall : (⟨γ₂ χ₂.D, μ₂⟩ : Chart).period.toNat < χ₂.period.toNat := by
    have h1 := H.proper₂.period_toNat
    have h2 : (⟨γ₂ χ₂.D, μ₂⟩ : Chart).period = μ₂.period := rfl
    have h3 : χ₂.period = χ'.period * μ₂.period := by
      unfold Chart.period at *; rw [pp₂]
    have h4 : (μ₂.period.toNat : ℤ) = μ₂.period := Int.toNat_of_nonneg hμ₂pos.le
    rw [h2]
    have : (μ₂.period.toNat : ℤ) < χ₂.period.toNat := by
      rw [h4, hqZ, h3]; nlinarith
    exact_mod_cast this
  obtain ⟨J₁, hJ₁, hs₁, hL₁⟩ := IH _ _ k b hnew hsmall
  refine ⟨J₁, hJ₁, hs₁, fun h0 => ?_⟩
  have h0' : (χ₂.ω.width : ℤ) = 0 := by exact_mod_cast h0
  rw [h0'] at ww₂
  have hμw : (0 : ℤ) ≤ μ₂.width := Nat.cast_nonneg _
  have hζw : (0 : ℤ) ≤ χ'.ω.width := Nat.cast_nonneg _
  have hpm : (0 : ℤ) ≤ χ'.ω.period * μ₂.width := mul_nonneg hdpos.le hμw
  have hprod : χ'.ω.period * (μ₂.width : ℤ) = 0 := by linarith
  have hμ0 : μ₂.width = 0 := by
    rcases mul_eq_zero.1 hprod with h | h
    · exact absurd h hdpos.ne'
    · exact_mod_cast h
  have hζ0 : χ'.ω.width = 0 := by
    have : (χ'.ω.width : ℤ) = 0 := by rw [hprod] at ww₂; linarith
    exact_mod_cast this
  have hemp : χ'.ω.IsLegalEmpty := ⟨hζ, (isEmptyMark_of_width hζ.1 hζ0).1⟩
  have hL : ListQuot V₁ μ₂.period J₁ := by
    have := hL₁ hμ0
    change ListQuot μ₁.E μ₂.period J₁ at this
    rwa [hR₁.inner] at this
  have h3 : χ₂.period = χ'.period * μ₂.period := by
    unfold Chart.period at *; rw [pp₂]
  rw [hE₁]
  apply listQuot_translate (hζ.isConnectedSkew_compose hV₁)
  rw [h3]
  change ListQuot (χ'.ω.compose V₁) (χ'.ω.period * μ₂.period) J₁
  refine ⟨fun x => ?_, fun y => ?_⟩
  · constructor
    · rintro ⟨hx, hdvd⟩
      obtain ⟨y, hy, rfl⟩ :=
        (residue_betaX_compose hemp hV₁ x).1 ⟨hx, (dvd_mul_right _ _).trans hdvd⟩
      obtain ⟨c, hc⟩ := hdvd
      have hm : μ₂.period ∣ y := ⟨c, mul_left_cancel₀ hdpos.ne' 
        (by change χ'.ω.period * _ = χ'.ω.period * _; rw [hc]; ring)⟩
      obtain ⟨x', hx', hyx⟩ := (hL.1 y).1 ⟨hy, hm⟩
      exact ⟨x', hx', by rw [hyx]; ring⟩
    · rintro ⟨x', hx', rfl⟩
      obtain ⟨hy, -⟩ : (μ₂.period * x') ∈ betaX V₁ ∧ μ₂.period ∣ μ₂.period * x' :=
        (hL.1 _).2 ⟨x', hx', rfl⟩
      have := (residue_betaX_compose hemp hV₁ (χ'.ω.period * (μ₂.period * x'))).2 ⟨_, hy, rfl⟩
      exact ⟨by rw [← mul_assoc] at this; exact this.1, ⟨x', by ring⟩⟩
  · constructor
    · rintro ⟨hx, hdvd⟩
      obtain ⟨z, hz, rfl⟩ :=
        (residue_betaY_compose hemp hV₁ y).1 ⟨hx, (dvd_mul_right _ _).trans hdvd⟩
      obtain ⟨c, hc⟩ := hdvd
      have hm : μ₂.period ∣ z := ⟨c, mul_left_cancel₀ hdpos.ne' 
        (by change χ'.ω.period * _ = χ'.ω.period * _; rw [hc]; ring)⟩
      obtain ⟨y', hy', hyx⟩ := (hL.2 z).1 ⟨hz, hm⟩
      exact ⟨y', hy', by rw [hyx]; ring⟩
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨hy, -⟩ : (μ₂.period * y') ∈ betaY V₁ ∧ μ₂.period ∣ μ₂.period * y' :=
        (hL.2 _).2 ⟨y', hy', rfl⟩
      have := (residue_betaY_compose hemp hV₁ (χ'.ω.period * (μ₂.period * y'))).2 ⟨_, hy, rfl⟩
      exact ⟨by rw [← mul_assoc] at this; exact this.1, ⟨y', by ring⟩⟩

/-- The induction of `prop:class-quotient`, on the period of the second chart. -/
theorem quotient_lists_aux {n : ℕ} (hJ : JointBelow n) :
    ∀ q : ℕ, ∀ (χ₁ χ₂ : Chart) (k b : ℕ), QuotientHyp n χ₁ χ₂ k b →
      χ₂.period.toNat = q → QuotientLists χ₁ χ₂ k b := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro χ₁ χ₂ k b H hq
  have IH : ∀ (χ₁' χ₂' : Chart) (k' b' : ℕ), QuotientHyp n χ₁' χ₂' k' b' →
      χ₂'.period.toNat < χ₂.period.toNat → QuotientLists χ₁' χ₂' k' b' :=
    fun χ₁' χ₂' k' b' H' hlt => ih _ (hq ▸ hlt) χ₁' χ₂' k' b' H' rfl
  have hFconn : IsConnectedSkew χ₁.parent := H.proper₁.2.2.2.isConnectedSkew_compose H.proper₁.1
  have hHconn : IsConnectedSkew χ₂.parent := H.proper₂.2.2.2.isConnectedSkew_compose H.proper₂.1
  have hq0 : 0 < χ₂.period.toNat := by have := H.proper₂.two_le_period; omega
  -- placing a fine mark on the first parent, up to rotation
  have place : ∀ (ζ : MarkedInner), ζ.IsLegal → 2 ≤ ζ.E.card → ∀ Q : Lambda,
      χ₁.parent ∈ fiberClass cellSchur ζ Q →
      (∀ χ₁₀ : Chart, QuotientHyp n χ₁₀ χ₂ k b → ∀ ψ : Chart, ψ.IsProperLegal →
        ψ.IsChartOf χ₁₀.parent → ψ.ω = ζ → QuotientLists χ₁₀ χ₂ k b) →
      QuotientLists χ₁ χ₂ k b := by
    intro ζ hζ hζE Q hF K
    obtain ⟨ψ, hψ, hc, hor, -⟩ := exists_chart_of_mem_fiberClass hζ hζE hF
    rcases hor with h | h
    · exact K χ₁ H ψ hψ hc h
    · apply QuotientLists.of_rotate H
      refine K χ₁.rotate H.rotate ψ.rotate hψ.rotate ?_ ?_
      · rw [Chart.parent_rotate H.proper₁]; exact Chart.isChartOf_rotate hψ hc
      · rw [Chart.rotate_ω, h, MarkedInner.rotate_rotate]
  by_cases hline : LineInner χ₂.ω
  · obtain ⟨ψ, hψ, hω, -, hc⟩ := Chart.IsProperLegal.exists_chart_of_line H.proper₂ hline
      hFconn.1 H.schur
    exact quotient_lists_direct H hψ hc hω
  · obtain ⟨χ', hχ'⟩ := Chart.exists_isSourceMinimal
      (F := χ₂.parent) ⟨χ₂, H.proper₂, 0, (translate_zero).symm⟩
    have hd := period_dvd_of_nonline hχ' H.proper₂ ⟨0, (translate_zero).symm⟩ hline
    have hmem : ∀ (χ : Chart), χ.IsSourceMinimal χ₂.parent →
        χ₁.parent ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := fun χ hχ =>
      H.full χ₂.parent ⟨hHconn, H.schur.symm⟩ χ hχ χ₁.parent ⟨hFconn, rfl⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hq0 hd) with heq | hlt
    · -- the second chart is itself a minimum
      have hmin : χ₂.IsSourceMinimal χ₂.parent := by
        refine ⟨H.proper₂, ⟨0, (translate_zero).symm⟩, fun χ'' h'' c'' => ?_⟩
        have e1 := H.proper₂.score_eq (F := χ₂.parent) ⟨0, (translate_zero).symm⟩
        have e2 := hχ'.1.score_eq hχ'.2.1
        rw [e1, ← heq, ← e2]
        exact hχ'.2.2 χ'' h'' c''
      exact place χ₂.ω H.proper₂.2.2.2 H.proper₂.2.2.1 _ (hmem χ₂ hmin)
        (fun χ₁₀ H₀ ψ hψ hc hω => quotient_lists_direct H₀ hψ hc hω)
    · exact place χ'.ω hχ'.1.2.2.2 hχ'.1.2.2.1 _ (hmem χ' hχ')
        (fun χ₁₀ H₀ ψ hψ hc hω => quotient_lists_recurse hJ H₀ IH hχ' hψ hc hω hd hlt)

/-- **The class quotient on the source lists.**  Under the hypotheses of `prop:class-quotient`, with
an empty fine mark, there is a connected `J` of span `k + b` whose upper and lower lists are the
entries of the lists of `E` divisible by `q`, divided by `q`. -/
theorem class_quotient_lists {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart} {k b : ℕ}
    (H : QuotientHyp n χ₁ χ₂ k b) :
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = k + b ∧
      (χ₂.ω.width = 0 → ListQuot χ₁.ω.E χ₂.period J) :=
  quotient_lists_aux hJ _ χ₁ χ₂ k b H rfl

end SkewRibbonPeriod
