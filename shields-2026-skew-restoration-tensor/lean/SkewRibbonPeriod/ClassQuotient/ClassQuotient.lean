-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/ClassQuotient/ClassQuotient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/ClassQuotient/ClassQuotient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/ClassQuotient/ClassQuotient.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.LowerFull
import SkewRibbonPeriod.StrictArea
import SkewRibbonPeriod.Faithful.Faithful
import SkewRibbonPeriod.ClassQuotient.Reassociation

/-!
# A class-valued divisible quotient

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `prop:class-quotient`).

Let `F = D ∘_ω E` and `H = C ∘_η U` be Schur-equal proper charts of periods `p = k q`, `k ≥ 2`,
whose common class has full source-minimal fibers, with widths `w_s = b q + w_f`.  Then there is a
connected `J` of span `k + b` with `s_E = s_{J ∘_η U}`.  The induction is on `q`: a line inner or a
fine minimum of period `q` is placed on `F` and divisible gluing finishes; a fresh minimum of
smaller period `d` is placed on both parents, the quotient parents are Schur-equal by
`lem:faithful`, and the lower full fibers of `lem:lower-full` supply the hypotheses of the
recursion.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The class of `P` has full source-minimal fibers: every member of the connected Schur class of
`P` lies in the fiber of every source-minimal chart of every member. -/
def FullFibers (P : Lambda) : Prop :=
  ∀ G, connectedClass P G → ∀ χ : Chart, χ.IsSourceMinimal G →
    ∀ H, connectedClass P H → H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)

/-- Under `JointBelow n`, the class of a connected diagram of area less than `n` has full
source-minimal fibers. -/
theorem fullFibers_of_below {n : ℕ} (hJ : JointBelow n) {X : Diagram} (hX : IsConnectedSkew X)
    (hn : X.card < n) : FullFibers (cellSchur X) := by
  intro G hG χ hχ H hH
  have hcard : G.card < n := by
    have := SkewGluing.card_eq_of_cellSchur_eq hX hG.1.1 hG.2
    omega
  rcases lower_full hJ hG.1 hcard with ⟨hno, -⟩ | ⟨-, hfull⟩
  · exact absurd ⟨χ, hχ.1, hχ.2.1⟩ hno
  · have hGP : cellSchur G = cellSchur X := hG.2
    rw [hGP] at hfull
    exact (hfull χ hχ H).1 hH

/-- The hypotheses of `prop:class-quotient` on two proper charts. -/
structure QuotientHyp (n : ℕ) (χ₁ χ₂ : Chart) (k b : ℕ) : Prop where
  proper₁ : χ₁.IsProperLegal
  proper₂ : χ₂.IsProperLegal
  area : χ₁.parent.card ≤ n
  schur : cellSchur χ₁.parent = cellSchur χ₂.parent
  full : FullFibers (cellSchur χ₁.parent)
  hk : 2 ≤ k
  period : χ₁.period = k * χ₂.period
  hb : b < k
  width : (χ₁.ω.width : ℤ) = b * χ₂.period + χ₂.ω.width

/-- The conclusion of `prop:class-quotient`. -/
def QuotientConcl (χ₁ χ₂ : Chart) (k b : ℕ) : Prop :=
  ∃ J : Diagram, IsConnectedSkew J ∧ span J = k + b ∧
    cellSchur χ₁.ω.E = cellSchur (χ₂.ω.compose J)

/-- Rotating the first chart preserves the hypotheses. -/
theorem QuotientHyp.rotate {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (h : QuotientHyp n χ₁ χ₂ k b) :
    QuotientHyp n χ₁.rotate χ₂ k b := by
  have hp := Chart.parent_rotate h.proper₁
  refine ⟨h.proper₁.rotate, h.proper₂, ?_, ?_, ?_, h.hk, ?_, h.hb, ?_⟩
  · rw [hp, Chart.card_rotate]; exact h.area
  · rw [hp, cellSchur_rotate]; exact h.schur
  · rw [hp, cellSchur_rotate]; exact h.full
  · exact h.period
  · have := h.width
    rw [Chart.rotate_ω, MarkedInner.width_rotate]
    exact this

theorem QuotientConcl.of_rotate {χ₁ χ₂ : Chart} {k b : ℕ} (h : QuotientConcl χ₁.rotate χ₂ k b) :
    QuotientConcl χ₁ χ₂ k b := by
  obtain ⟨J, hJ, hs, hE⟩ := h
  refine ⟨J, hJ, hs, ?_⟩
  rw [← hE, Chart.rotate_ω, MarkedInner.rotate_E, cellSchur_rotate]

/-- A divisor of a period is at least two and divides the period of the coarse chart. -/
private theorem toNat_dvd_of_int {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ∣ b) :
    a.toNat ∣ b.toNat := by
  lift a to ℕ using ha
  lift b to ℕ using hb
  simpa using Int.natCast_dvd_natCast.mp h

/-- The base case: a proper chart of `F` carrying the mark of the second chart. -/
theorem class_quotient_direct {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b)
    {ψ : Chart} (hψ : ψ.IsProperLegal) (hc : ψ.IsChartOf χ₁.parent) (hω : ψ.ω = χ₂.ω) :
    QuotientConcl χ₁ χ₂ k b := by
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
  refine ⟨V, hV, ?_, ?_⟩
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
  · rw [hE, cellSchur_translate, hω]

/-- The antitransposition `γ` of a reassociation is an involution. -/
theorem gamma_involutive {ω η μ : MarkedInner} {V : Diagram} {γ : Diagram → Diagram}
    (h : MarkedInner.IsReassociation ω η V μ γ) (J : Diagram) : γ (γ J) = J := by
  rcases h.gamma with h1 | ⟨h1, -⟩
  · rw [h1]; rfl
  · rw [h1]; exact antitranspose_antitranspose

theorem gamma_span {ω η μ : MarkedInner} {V : Diagram} {γ : Diagram → Diagram}
    (h : MarkedInner.IsReassociation ω η V μ γ) (J : Diagram) : span (γ J) = span J := by
  rcases h.gamma with h1 | ⟨h1, -⟩
  · rw [h1]; rfl
  · rw [h1]; exact span_antitranspose

theorem gamma_card {ω η μ : MarkedInner} {V : Diagram} {γ : Diagram → Diagram}
    (h : MarkedInner.IsReassociation ω η V μ γ) (J : Diagram) : (γ J).card = J.card := by
  rcases h.gamma with h1 | ⟨h1, -⟩
  · rw [h1]; rfl
  · rw [h1]; exact card_antitranspose J

/-- The recursive step: a fresh source-minimal chart `χ'` of the second parent, of smaller period,
is placed on both parents and the quotient parents satisfy the hypotheses at a smaller period. -/
theorem class_quotient_recurse {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart} {k b : ℕ}
    (H : QuotientHyp n χ₁ χ₂ k b)
    (IH : ∀ (χ₁' χ₂' : Chart) (k' b' : ℕ), QuotientHyp n χ₁' χ₂' k' b' →
      χ₂'.period.toNat < χ₂.period.toNat → QuotientConcl χ₁' χ₂' k' b')
    {ψ χ' : Chart} (hχ' : χ'.IsSourceMinimal χ₂.parent) (hψ : ψ.IsProperLegal)
    (hc : ψ.IsChartOf χ₁.parent) (hω : ψ.ω = χ'.ω)
    (hd : χ'.period.toNat ∣ χ₂.period.toNat) (hlt : χ'.period.toNat < χ₂.period.toNat) :
    QuotientConcl χ₁ χ₂ k b := by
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
  obtain ⟨J₁, hJ₁, hs₁, hE₁'⟩ := IH _ _ k b hnew hsmall
  change cellSchur μ₁.E = cellSchur (μ₂.compose J₁) at hE₁'
  -- assemble
  have hJ₁' : IsConnectedSkew (μ₂.compose J₁) := hR₂.legal.isConnectedSkew_compose hJ₁
  refine ⟨γ₂ J₁, hR₂.connected_gamma hJ₁, ?_, ?_⟩
  · rw [gamma_span hR₂]; exact hs₁
  · rw [hE₁, cellSchur_translate]
    have hVV : cellSchur V₁ = cellSchur (μ₂.compose J₁) := by rw [← hR₁.inner]; exact hE₁'
    have h1 := SkewGluing.cellSchur_compose_eq hζ hV₁ hJ₁' hVV
    rw [h1, hR₂.compose_eq _ (hR₂.connected_gamma hJ₁), gamma_involutive hR₂,
      MarkedInner.compose_translate, cellSchur_translate]

/-- A source-minimal chart divides the period of every proper chart at its source with a nonline
inner.  The fresh inner need not be nonline. -/
theorem period_dvd_of_nonline {F : Diagram} {χ χ' : Chart} (hχ : χ.IsSourceMinimal F)
    (h' : χ'.IsProperLegal) (c' : χ'.IsChartOf F) (hnl : ¬ LineInner χ'.ω) :
    χ.period.toNat ∣ χ'.period.toNat := by
  obtain ⟨h, c, hmin⟩ := hχ
  have hp0 : 0 < χ.period.toNat := by have := h.two_le_period; omega
  have hq0 : 0 < χ'.period.toNat := by have := h'.two_le_period; omega
  by_contra hn
  by_cases hd' : χ'.period.toNat ∣ χ.period.toNat
  · have hlt : χ'.period.toNat < χ.period.toNat :=
      lt_of_le_of_ne (Nat.le_of_dvd hp0 hd') (fun e => hn (e ▸ dvd_rfl))
    have hs := score_lt_of_dvd (N := span F) hd' hlt
    rw [← h.score_eq c, ← h'.score_eq c'] at hs
    exact absurd (hmin χ' h' c') (not_le.mpr hs)
  · by_cases hg : 1 < Nat.gcd χ.period.toNat χ'.period.toNat
    · obtain ⟨ψ, hψ, cψ, hper⟩ := Chart.IsProperLegal.exists_gcd_root h h' c c' hn hd' hg
      have hs := score_gcd_lt_left (N := span F) hp0 hn
      have hψs := hψ.score_eq cψ
      have hper' : ψ.period.toNat = Nat.gcd χ.period.toNat χ'.period.toNat := by omega
      rw [hper'] at hψs
      rw [← hψs, ← h.score_eq c] at hs
      exact absurd (hmin ψ hψ cψ) (not_le.mpr hs)
    · have hcop : Nat.gcd χ.period.toNat χ'.period.toNat = 1 := by
        have := Nat.gcd_pos_of_pos_left χ'.period.toNat hp0
        omega
      have hcop' : Int.gcd χ.period χ'.period = 1 := by
        have e₁ : χ.period.natAbs = χ.period.toNat := by
          have := h.2.2.2.period_pos; unfold Chart.period at *; omega
        have e₂ : χ'.period.natAbs = χ'.period.toNat := by
          have := h'.2.2.2.period_pos; unfold Chart.period at *; omega
        change Nat.gcd χ.period.natAbs χ'.period.natAbs = 1
        rw [e₁, e₂]
        exact hcop
      obtain ⟨-, -, hline⟩ := Chart.IsProperLegal.coprime_periods_line h h' c c' hcop'
      exact hnl (hline.imp (fun x => x.2) (fun x => x.2))

/-- The induction of `prop:class-quotient`, on the period of the second chart. -/
theorem class_quotient_aux {n : ℕ} (hJ : JointBelow n) :
    ∀ q : ℕ, ∀ (χ₁ χ₂ : Chart) (k b : ℕ), QuotientHyp n χ₁ χ₂ k b →
      χ₂.period.toNat = q → QuotientConcl χ₁ χ₂ k b := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro χ₁ χ₂ k b H hq
  have IH : ∀ (χ₁' χ₂' : Chart) (k' b' : ℕ), QuotientHyp n χ₁' χ₂' k' b' →
      χ₂'.period.toNat < χ₂.period.toNat → QuotientConcl χ₁' χ₂' k' b' :=
    fun χ₁' χ₂' k' b' H' hlt => ih _ (hq ▸ hlt) χ₁' χ₂' k' b' H' rfl
  have hFconn : IsConnectedSkew χ₁.parent := H.proper₁.2.2.2.isConnectedSkew_compose H.proper₁.1
  have hHconn : IsConnectedSkew χ₂.parent := H.proper₂.2.2.2.isConnectedSkew_compose H.proper₂.1
  have hq0 : 0 < χ₂.period.toNat := by have := H.proper₂.two_le_period; omega
  -- placing a fine mark on the first parent, up to rotation
  have place : ∀ (ζ : MarkedInner), ζ.IsLegal → 2 ≤ ζ.E.card → ∀ Q : Lambda,
      χ₁.parent ∈ fiberClass cellSchur ζ Q →
      (∀ χ₁₀ : Chart, QuotientHyp n χ₁₀ χ₂ k b → ∀ ψ : Chart, ψ.IsProperLegal →
        ψ.IsChartOf χ₁₀.parent → ψ.ω = ζ → QuotientConcl χ₁₀ χ₂ k b) →
      QuotientConcl χ₁ χ₂ k b := by
    intro ζ hζ hζE Q hF K
    obtain ⟨ψ, hψ, hc, hor, -⟩ := exists_chart_of_mem_fiberClass hζ hζE hF
    rcases hor with h | h
    · exact K χ₁ H ψ hψ hc h
    · apply QuotientConcl.of_rotate
      refine K χ₁.rotate H.rotate ψ.rotate hψ.rotate ?_ ?_
      · rw [Chart.parent_rotate H.proper₁]; exact Chart.isChartOf_rotate hψ hc
      · rw [Chart.rotate_ω, h, MarkedInner.rotate_rotate]
  by_cases hline : LineInner χ₂.ω
  · obtain ⟨ψ, hψ, hω, -, hc⟩ := Chart.IsProperLegal.exists_chart_of_line H.proper₂ hline
      hFconn.1 H.schur
    exact class_quotient_direct H hψ hc hω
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
        (fun χ₁₀ H₀ ψ hψ hc hω => class_quotient_direct H₀ hψ hc hω)
    · exact place χ'.ω hχ'.1.2.2.2 hχ'.1.2.2.1 _ (hmem χ' hχ')
        (fun χ₁₀ H₀ ψ hψ hc hω => class_quotient_recurse hJ H₀ IH hχ' hψ hc hω hd hlt)

/-- **`prop:class-quotient`.**  Let `F = D ∘_ω E` and `H = C ∘_η U` be Schur-equal proper charts,
below the area bound of `JointBelow n`, whose common class has full source-minimal fibers.  If the
periods satisfy `p = k q` with `k ≥ 2` and the widths satisfy `w_s = b q + w_f` with `b < k`, then
there is a connected `J` of span `k + b` with `s_E = s_{J ∘_η U}`.  No source minimum of either
chart is required. -/
theorem class_quotient {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart} (h₁ : χ₁.IsProperLegal)
    (h₂ : χ₂.IsProperLegal) (harea : χ₁.parent.card ≤ n)
    (hs : cellSchur χ₁.parent = cellSchur χ₂.parent)
    (hfull : FullFibers (cellSchur χ₁.parent)) {k b : ℕ} (hk : 2 ≤ k)
    (hp : χ₁.period = k * χ₂.period) (hb : b < k)
    (hw : (χ₁.ω.width : ℤ) = b * χ₂.period + χ₂.ω.width) :
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = k + b ∧
      cellSchur χ₁.ω.E = cellSchur (χ₂.ω.compose J) :=
  class_quotient_aux hJ _ χ₁ χ₂ k b ⟨h₁, h₂, harea, hs, hfull, hk, hp, hb, hw⟩ rfl

end SkewRibbonPeriod
