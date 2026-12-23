-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientLists.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientLists.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientLists.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientCompose
import SkewRibbonPeriod.Aligned.LiftSection.QuotientLiteral

/-!
# The class quotient at a coincident mark, read on the source lists

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`), with the induction of
`prop:class-quotient`.

Under the hypotheses of `prop:class-quotient` and a fine mark that is empty or ordinary-(a)
coincident (`CoinA`), there is a connected `J` of span `k + b` and a phase `ρ` (zero at width zero,
strictly between `0` and the width otherwise) such that the entries of the source lists of `E`
congruent to `ρ` modulo `q` are `q` times the lists of `J`, plus `ρ` (`posQuot`).  The recursion of
`quotient_lists_aux` carries over: a fresh minimum `ζ` of period `d` is placed on both parents, the
quotient mark `μ` is again empty or coincident with `τ = d τ' + σ` (`PhaseClosure`), the residue
quotient of `ζ ∘ V` passes through `ResidueQuotient.compose`, and the half-turn of the first chart
sends the phase to `w - ρ` (`residueQuotient_of_rotate`).

`PhaseClosure` is the one statement not proved here (`scripts/check_positive_quotient_recursion.py`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **The phases of a reassociation** (statement; `scripts/check_positive_quotient_recursion.py`):
if a positive ordinary-(a) coincident mark `η` of phase `τ` on `ζ ∘ V` is the reassociation of
`ζ` and `μ`,
then `ζ` and `μ` are each empty or ordinary-(a) coincident, with phases `σ`, `τ'`, and
`τ = d τ' + σ` for the period `d` of `ζ`. -/
def PhaseClosure : Prop :=
  ∀ {ζ η μ : MarkedInner} {V : Diagram} {γ : Diagram → Diagram} {τ : ℤ},
    IsConnectedSkew V → η.E = ζ.compose V → MarkedInner.IsReassociation ζ η V μ γ →
    CoinA η τ → 0 < η.width → ∃ σ τ' : ℤ, CoinA ζ σ ∧ CoinA μ τ' ∧ τ = ζ.period * τ' + σ

/-- **The offset quotient of the source lists** at a coincident fine mark. -/
def PosQuot (χ₁ χ₂ : Chart) (k b : ℕ) : Prop :=
  ∀ σ : ℤ, CoinA χ₂.ω σ → ∃ (ρ : ℤ) (J : Diagram), IsConnectedSkew J ∧ span J = k + b ∧
    (χ₂.ω.width = 0 → ρ = 0) ∧ (0 < χ₂.ω.width → 0 < ρ ∧ ρ < χ₂.ω.width) ∧
    ResidueQuotient χ₁.ω.E χ₂.period ρ J

/-- The span of the coarse inner, with the width of the fine chart. -/
theorem QuotientHyp.span_E' {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b) :
    (span χ₁.ω.E : ℤ) = (k + b) * χ₂.period + χ₂.ω.width := by
  have h1 : (span χ₁.ω.E : ℤ) = χ₁.period + χ₁.ω.width := H.proper₁.2.2.2.1.span_eq
  have h2 := H.period
  have h3 := H.width
  rw [h1, h2, h3]; ring

/-- Rotating the first chart preserves the conclusion, with the phase `w - ρ`. -/
theorem PosQuot.of_rotate {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b)
    (h : PosQuot χ₁.rotate χ₂ k b) : PosQuot χ₁ χ₂ k b := by
  intro σ hσ
  obtain ⟨ρ, J, hJ, hs, h0, hr, hq⟩ := h σ hσ
  have hE : IsConnectedSkew χ₁.ω.E := H.proper₁.2.2.2.1.1
  rw [Chart.rotate_ω, MarkedInner.rotate_E] at hq
  refine ⟨(χ₂.ω.width : ℤ) - ρ, rotate J, isConnectedSkew_rotate hJ, by rw [span_rotate, hs],
    fun h' => ?_, fun h' => ?_, ?_⟩
  · have := h0 h'; rw [h', this]; simp
  · have := hr h'; constructor <;> linarith [this.1, this.2]
  · refine residueQuotient_of_rotate hE hJ ?_ hs hq
    rw [H.span_E']; push_cast; rfl

/-- The base case: a proper chart of `F` carrying the mark of the second chart. -/
theorem posQuot_direct {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b)
    {ψ : Chart} (hψ : ψ.IsProperLegal) (hc : ψ.IsChartOf χ₁.parent) (hω : ψ.ω = χ₂.ω) :
    PosQuot χ₁ χ₂ k b := by
  intro σ hσ
  have hq : 0 < χ₂.period := H.proper₂.2.2.2.period_pos
  have hψp : ψ.period = χ₂.period := by
    unfold Chart.period; rw [hω]
  have hlt : ψ.period < χ₁.period := by
    rw [H.period, hψp]
    have := H.hk
    nlinarith
  have hdvd : ψ.period ∣ χ₁.period := by
    rw [H.period, hψp]; exact ⟨k, by ring⟩
  obtain ⟨V, t, hV, hV2, hE, -, -⟩ := gluing_divisible hψ H.proper₁ hc ⟨0, (SkewGluing.translate_zero).symm⟩
    hlt hdvd
  have hspE : (span χ₁.ω.E : ℤ) = χ₁.period + χ₁.ω.width := H.proper₁.2.2.2.1.span_eq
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
  have hsp : span V = k + b := by exact_mod_cast h5
  have hηl : χ₂.ω.IsLegal := H.proper₂.2.2.2
  have hC : IsConnectedSkew (χ₂.ω.compose V) := hηl.isConnectedSkew_compose hV
  refine ⟨σ, V, hV, hsp, fun h0 => hσ.phase_zero h0, fun h0 => hσ.phase_range h0, ?_⟩
  rw [hE, hω]
  have := residueQuotient_coinA hσ hV
  exact ⟨fun x => by rw [mem_betaX_translate hC]; exact this.1 x,
    fun y => by rw [mem_betaY_translate hC]; exact this.2 y⟩

/-- The arithmetic of the phase range through a composite. -/
theorem phase_range_comp {d wm wz w σ ρ' : ℤ} (hd : 0 < d) (hw : w = d * wm + wz) (hwpos : 0 < w)
    (hwm : 0 ≤ wm) (hwz : 0 ≤ wz) (hρ0 : wm = 0 → ρ' = 0) (hρr : 0 < wm → 0 < ρ' ∧ ρ' < wm)
    (hσ0 : wz = 0 → σ = 0) (hσr : 0 < wz → 0 < σ ∧ σ < wz) :
    0 < d * ρ' + σ ∧ d * ρ' + σ < w := by
  rcases hwm.eq_or_lt with hm | hm
  · have h0 : ρ' = 0 := hρ0 hm.symm
    have hz : 0 < wz := by rw [← hm] at hw; linarith
    obtain ⟨a1, a2⟩ := hσr hz
    rw [h0]; constructor <;> nlinarith
  · obtain ⟨b1, b2⟩ := hρr hm
    rcases hwz.eq_or_lt with hz | hz
    · have := hσ0 hz.symm
      rw [this]; constructor <;> nlinarith
    · obtain ⟨a1, a2⟩ := hσr hz
      constructor <;> nlinarith

/-- The recursive step. -/
theorem posQuot_recurse (hP : PhaseClosure) {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart}
    {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b) (hw : 0 < χ₂.ω.width)
    (IH : ∀ (χ₁' χ₂' : Chart) (k' b' : ℕ), QuotientHyp n χ₁' χ₂' k' b' →
      χ₂'.period.toNat < χ₂.period.toNat → PosQuot χ₁' χ₂' k' b')
    {ψ χ' : Chart} (hχ' : χ'.IsSourceMinimal χ₂.parent) (hψ : ψ.IsProperLegal)
    (hc : ψ.IsChartOf χ₁.parent) (hω : ψ.ω = χ'.ω)
    (hd : χ'.period.toNat ∣ χ₂.period.toNat) (hlt : χ'.period.toNat < χ₂.period.toNat) :
    PosQuot χ₁ χ₂ k b := by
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
    gluing_divisible hψ H.proper₁ hc ⟨0, (SkewGluing.translate_zero).symm⟩ (hψp ▸ hltp) (hψp ▸ hdvdp)
  obtain ⟨V₂, t₂, hV₂, hV₂2, hE₂, ⟨μ₂, γ₂, hR₂⟩, -⟩ :=
    gluing_divisible hχ'.1 H.proper₂ hχ'.2.1 ⟨0, (SkewGluing.translate_zero).symm⟩ hltq hdvdq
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
  intro σ hσ
  have hE₂' : χ₂.ω.E = (χ'.ω.translate t₂).compose V₂ := by
    rw [hE₂]; exact (MarkedInner.compose_translate t₂ V₂ χ'.ω).symm
  obtain ⟨σz, τ', hζσ, hμσ, hτ⟩ := hP hV₂ hE₂' hR₂ hσ hw
  obtain ⟨ρ', J₁, hJ₁, hs₁, hρ0, hρr, hRQ⟩ := IH _ _ k b hnew hsmall τ' hμσ
  have hdZ' : (χ'.ω.translate t₂).period = χ'.ω.period := MarkedInner.period_translate _ _
  rw [hdZ'] at hτ
  have hXc : IsConnectedSkew (χ'.ω.compose V₁) := hζ.isConnectedSkew_compose hV₁
  have hA : ResidueQuotient χ₁.ω.E χ'.ω.period σz V₁ := by
    have h1 := residueQuotient_coinA hζσ hV₁
    rw [MarkedInner.compose_translate, hdZ'] at h1
    rw [hE₁]
    exact ⟨fun x => by rw [mem_betaX_translate hXc, ← mem_betaX_translate hXc t₂]; exact h1.1 x,
      fun y => by rw [mem_betaY_translate hXc, ← mem_betaY_translate hXc t₂]; exact h1.2 y⟩
  have hB : ResidueQuotient V₁ μ₂.period ρ' J₁ := by
    change ResidueQuotient μ₁.E μ₂.period ρ' J₁ at hRQ
    rwa [hR₁.inner] at hRQ
  have h3 : χ₂.period = χ'.ω.period * μ₂.period := by
    unfold Chart.period at *; rw [pp₂]
  have hC : ResidueQuotient χ₁.ω.E χ₂.period (χ'.ω.period * ρ' + σz) J₁ := by
    rw [h3]; exact ResidueQuotient.compose (d := χ'.ω.period) hdpos.ne' hA hB
  refine ⟨χ'.ω.period * ρ' + σz, J₁, hJ₁, hs₁, fun h0 => absurd h0 hw.ne', fun _ => ?_, hC⟩
  have hw2 : (χ₂.ω.width : ℤ) = χ'.ω.period * μ₂.width + χ'.ω.width := ww₂
  have hwpos : (0 : ℤ) < χ₂.ω.width := by exact_mod_cast hw
  have hζσ' : (χ'.ω.translate t₂).width = χ'.ω.width := MarkedInner.width_translate _ _
  have hσ0 : χ'.ω.width = 0 → σz = 0 := fun h0 => hζσ.phase_zero (by rw [hζσ', h0])
  have hσr : 0 < χ'.ω.width → 0 < σz ∧ σz < χ'.ω.width := fun h0 => by
    have := hζσ.phase_range (by rw [hζσ']; exact h0)
    rwa [hζσ'] at this
  exact phase_range_comp (d := χ'.ω.period) (wm := μ₂.width) (wz := χ'.ω.width) hdpos hw2 hwpos
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (fun h => hρ0 (by exact_mod_cast h))
    (fun h => hρr (by exact_mod_cast h)) (fun h => hσ0 (by exact_mod_cast h))
    (fun h => hσr (by exact_mod_cast h))

/-- The induction of `prop:class-quotient`, on the period of the second chart, at a coincident
fine mark. -/
theorem posQuot_aux (hP : PhaseClosure) {n : ℕ} (hJ : JointBelow n) :
    ∀ q : ℕ, ∀ (χ₁ χ₂ : Chart) (k b : ℕ), QuotientHyp n χ₁ χ₂ k b →
      χ₂.period.toNat = q → PosQuot χ₁ χ₂ k b := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro χ₁ χ₂ k b H hq
  by_cases hw0 : χ₂.ω.width = 0
  · intro σ hσ
    obtain ⟨J, hJc, hs, hL⟩ := class_quotient_lists hJ H
    exact ⟨0, J, hJc, hs, fun _ => rfl, fun h => absurd hw0 h.ne', by
      exact (residueQuotient_zero_iff _ _ _).2 (hL hw0)⟩
  have hw : 0 < χ₂.ω.width := Nat.pos_of_ne_zero hw0
  have IH : ∀ (χ₁' χ₂' : Chart) (k' b' : ℕ), QuotientHyp n χ₁' χ₂' k' b' →
      χ₂'.period.toNat < χ₂.period.toNat → PosQuot χ₁' χ₂' k' b' :=
    fun χ₁' χ₂' k' b' H' hlt => ih _ (hq ▸ hlt) χ₁' χ₂' k' b' H' rfl
  have hFconn : IsConnectedSkew χ₁.parent := H.proper₁.2.2.2.isConnectedSkew_compose H.proper₁.1
  have hHconn : IsConnectedSkew χ₂.parent := H.proper₂.2.2.2.isConnectedSkew_compose H.proper₂.1
  have hq0 : 0 < χ₂.period.toNat := by have := H.proper₂.two_le_period; omega
  have place : ∀ (ζ : MarkedInner), ζ.IsLegal → 2 ≤ ζ.E.card → ∀ Q : Lambda,
      χ₁.parent ∈ fiberClass cellSchur ζ Q →
      (∀ χ₁₀ : Chart, QuotientHyp n χ₁₀ χ₂ k b → ∀ ψ : Chart, ψ.IsProperLegal →
        ψ.IsChartOf χ₁₀.parent → ψ.ω = ζ → PosQuot χ₁₀ χ₂ k b) →
      PosQuot χ₁ χ₂ k b := by
    intro ζ hζ hζE Q hF K
    obtain ⟨ψ, hψ, hc, hor, -⟩ := exists_chart_of_mem_fiberClass hζ hζE hF
    rcases hor with h | h
    · exact K χ₁ H ψ hψ hc h
    · apply PosQuot.of_rotate H
      refine K χ₁.rotate H.rotate ψ.rotate hψ.rotate ?_ ?_
      · rw [Chart.parent_rotate H.proper₁]; exact Chart.isChartOf_rotate hψ hc
      · rw [Chart.rotate_ω, h, MarkedInner.rotate_rotate]
  by_cases hline : LineInner χ₂.ω
  · obtain ⟨ψ, hψ, hω, -, hc⟩ := Chart.IsProperLegal.exists_chart_of_line H.proper₂ hline
      hFconn.1 H.schur
    exact posQuot_direct H hψ hc hω
  · obtain ⟨χ', hχ'⟩ := Chart.exists_isSourceMinimal
      (F := χ₂.parent) ⟨χ₂, H.proper₂, 0, (SkewGluing.translate_zero).symm⟩
    have hd := period_dvd_of_nonline hχ' H.proper₂ ⟨0, (SkewGluing.translate_zero).symm⟩ hline
    have hmem : ∀ (χ : Chart), χ.IsSourceMinimal χ₂.parent →
        χ₁.parent ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := fun χ hχ =>
      H.full χ₂.parent ⟨hHconn, H.schur.symm⟩ χ hχ χ₁.parent ⟨hFconn, rfl⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_dvd hq0 hd) with heq | hlt
    · have hmin : χ₂.IsSourceMinimal χ₂.parent := by
        refine ⟨H.proper₂, ⟨0, (SkewGluing.translate_zero).symm⟩, fun χ'' h'' c'' => ?_⟩
        have e1 := H.proper₂.score_eq (F := χ₂.parent) ⟨0, (SkewGluing.translate_zero).symm⟩
        have e2 := hχ'.1.score_eq hχ'.2.1
        rw [e1, ← heq, ← e2]
        exact hχ'.2.2 χ'' h'' c''
      exact place χ₂.ω H.proper₂.2.2.2 H.proper₂.2.2.1 _ (hmem χ₂ hmin)
        (fun χ₁₀ H₀ ψ hψ hc hω => posQuot_direct H₀ hψ hc hω)
    · exact place χ'.ω hχ'.1.2.2.2 hχ'.1.2.2.1 _ (hmem χ' hχ')
        (fun χ₁₀ H₀ ψ hψ hc hω => posQuot_recurse hP hJ H₀ hw IH hχ' hψ hc hω hd hlt)

/-- **The class quotient on the source lists at a coincident fine mark.** -/
theorem posQuot (hP : PhaseClosure) {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart} {k b : ℕ}
    (H : QuotientHyp n χ₁ χ₂ k b) : PosQuot χ₁ χ₂ k b :=
  posQuot_aux hP hJ _ χ₁ χ₂ k b H rfl

end SkewRibbonPeriod
