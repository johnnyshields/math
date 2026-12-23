-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseUniqRecurse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseUniqRecurse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseUniqRecurse.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositivePhaseUniq
import SkewRibbonPeriod.Aligned.LiftSection.PhaseClosureRecurse

/-!
# The recursive step of the residue-phase induction

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`), with the induction of
`prop:class-quotient`.

`posUniq_recurse_core` is the recursive step of `PosUniq` for a fresh minimum `ζ` placed exactly on
the first parent.  The residue phase `ρ` of the coarse inner is congruent to the phase `σz` of `ζ`
modulo its period (`class_force`), so `ρ = d ρ'' + σz` and `ρ''` is a residue phase of the quotient
inner; the window and the residue quotient descend through `ζ` (`firstWin_descend`,
`residueQuotient_decompose`), and the induction hypothesis gives `ρ'' = τ'`, whence `ρ = σ`.  A
case-(b) minimum descends through the antitransposition, as in `posQuotAB_recurse`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor


/-- A legal mark has width below its period. -/
theorem legal_width_lt_period {ω : MarkedInner} (h : ω.IsLegal) :
    (ω.width : ℤ) < ω.period := by
  by_cases hW : ω.W = ∅
  · rw [MarkedInner.width_eq_zero_of_eq_empty hW]
    have := h.period_pos
    simpa using this
  · have hne : ω.W.Nonempty := Finset.nonempty_iff_ne_empty.2 hW
    have h2 := MarkedInner.IsLegalNonempty.width_lt_period ⟨h, hne⟩
    have e : ω.widthZ = (ω.width : ℤ) := rfl
    omega

/-- The phase of an empty or ordinary coincident mark lies in `[0, period)`. -/
theorem coinKind_phase_range {ω : MarkedInner} {s : ℤ} (hl : ω.IsLegal) (h : CoinKind ω s) :
    0 ≤ s ∧ s < ω.period := by
  rcases h with ⟨-, h0, -⟩ | ⟨hW, hp, -⟩
  · have := hl.period_pos
    omega
  · obtain ⟨h1, h2, -⟩ := hp
    have := MarkedInner.IsLegalNonempty.width_lt_period ⟨hl, hW⟩
    omega

/-- A coincident mark of case (b) is `CoinKind`. -/
theorem CoinKind.of_coinB {ω : MarkedInner} {s : ℤ} (h : CoinB ω s) : CoinKind ω s :=
  Or.inr ⟨h.2.1, h.2.2.2, Or.inr h.2.2.1⟩

/-- Translating a mark preserves its kind. -/
theorem kind_of_translate {ω : MarkedInner} {u : ℤ × ℤ} {s : ℤ} (h : CoinKind (ω.translate u) s) :
    ω.W = ∅ ∨ (ω.W.Nonempty ∧ (ω.case = .a ∨ ω.case = .b)) := by
  rcases h with ⟨hW, -, -⟩ | ⟨hW, -, hc⟩
  · left
    have h1 : SkewGluing.translate u ω.W = ∅ := hW
    ext y
    simp only [Finset.notMem_empty, iff_false]
    intro hy
    have : y + u ∈ SkewGluing.translate u ω.W := by
      rw [mem_translate]; simpa using hy
    rw [h1] at this
    simp at this
  · right
    refine ⟨?_, hc⟩
    obtain ⟨x, hx⟩ : (SkewGluing.translate u ω.W).Nonempty := hW
    rw [mem_translate] at hx
    exact ⟨_, hx⟩

set_option maxHeartbeats 4000000 in
theorem posUniq_recurse_core {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart}
    {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b) (hw : 0 < χ₂.ω.width)
    (IH : ∀ (χ₁' χ₂' : Chart) (k' b' : ℕ), QuotientHyp n χ₁' χ₂' k' b' →
      χ₂'.period.toNat < χ₂.period.toNat → PosUniq χ₁' χ₂' k' b')
    {ψ χ' : Chart} (hχ' : χ'.IsSourceMinimal χ₂.parent) (hψ : ψ.IsProperLegal)
    (hc : ψ.IsChartOf χ₁.parent) (hω : ψ.ω = χ'.ω)
    (hd : χ'.period.toNat ∣ χ₂.period.toNat) (hlt : χ'.period.toNat < χ₂.period.toNat) :
    PosUniq χ₁ χ₂ k b := by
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
  intro σ hσ hFW ρ J hJc hsJ hρ0 hρw hQ
  have hE₂' : χ₂.ω.E = (χ'.ω.translate t₂).compose V₂ := by
    rw [hE₂]; exact (MarkedInner.compose_translate t₂ V₂ χ'.ω).symm
  have hdZ' : (χ'.ω.translate t₂).period = χ'.ω.period := MarkedInner.period_translate _ _
  have hd2' : 2 ≤ (χ'.ω.translate t₂).period := by
    rw [hdZ']; change 2 ≤ χ'.period; omega
  obtain ⟨σz, τ', hτ, hcases⟩ := phaseClosure_ab hζ₂ hd2' hV₂ hE₂' hR₂ hσ hw
  rw [hdZ'] at hτ
  have hXc : IsConnectedSkew (χ'.ω.compose V₁) := hζ.isConnectedSkew_compose hV₁
  have h3 : χ₂.period = χ'.ω.period * μ₂.period := by
    unfold Chart.period at *; rw [pp₂]
  have hw2 : (χ₂.ω.width : ℤ) = χ'.ω.period * μ₂.width + χ'.ω.width := ww₂
  have hζσ' : (χ'.ω.translate t₂).width = χ'.ω.width := MarkedInner.width_translate _ _
  have hwlt : (χ₂.ω.width : ℤ) < χ₂.ω.period := hσ.width_lt_period
  have hwζ : (χ'.ω.width : ℤ) < χ'.ω.period := legal_width_lt_period hζ
  have hq'cast : ((μ₂.period.toNat : ℕ) : ℤ) = μ₂.period := Int.toNat_of_nonneg hμ₂pos.le
  have hdpos' : (0 : ℤ) < χ'.ω.period := hdpos
  have hR2 : 2 ≤ k + b := by have := H.hk; omega
  have hper_eq : χ₂.period = χ₂.ω.period := rfl
  have hEcomp : χ₁.ω.E = translate (t₁ - t₂) ((χ'.ω.translate t₂).compose V₁) := by
    rw [hE₁, MarkedInner.compose_translate, SkewGluing.translate_translate]
    congr 1; abel
  have hspV : (span V₁ : ℤ) = (k + b) * μ₂.period + μ₂.width := by
    have h1 := H.span_E'
    have h2 := MarkedInner.span_compose hV₁ hζ₂
    have h4 : (span χ₁.ω.E : ℤ) = span ((χ'.ω.translate t₂).compose V₁) := by
      rw [hEcomp, span_translate]
    rw [h2, hdZ', hζσ'] at h4
    rw [h4, h3, hw2] at h1
    have : χ'.ω.period * (span V₁ : ℤ) = χ'.ω.period * ((k + b) * μ₂.period + μ₂.width) := by
      linarith
    exact mul_left_cancel₀ hdpos'.ne' this
  have hm : (k + b) * μ₂.period.toNat ≤ span V₁ := by
    have hm' : (((k + b) * μ₂.period.toNat : ℕ) : ℤ) ≤ (span V₁ : ℤ) := by
      push_cast; rw [hq'cast, hspV]
      have : (0 : ℤ) ≤ μ₂.width := Nat.cast_nonneg _
      linarith
    exact_mod_cast hm'
  have finish : ∀ (V₁' V₂' : Diagram) (σz τ' : ℤ), CoinKind (χ'.ω.translate t₂) σz →
      σ = χ'.ω.period * τ' + σz →
      ResidueQuotient χ₁.ω.E χ'.ω.period σz V₁' → ResidueQuotient χ₂.ω.E χ'.ω.period σz V₂' →
      (∀ ρ'' : ℤ, 0 ≤ ρ'' → ρ'' ≤ μ₂.width → ResidueQuotient V₁' μ₂.period ρ'' J →
        FirstWin V₁' V₂' μ₂.period → ρ'' = τ') → ρ = σ := by
    intro V₁' V₂' σz τ' hk hτ hA hU hmu
    obtain ⟨hσz0, hσzd'⟩ := coinKind_phase_range hζ₂ hk
    rw [hdZ'] at hσzd'
    have hq'pos : 0 < μ₂.period.toNat := by have := hμ₂pos; omega
    have hρq : ρ < (χ'.ω.translate t₂).period * ((μ₂.period.toNat : ℕ) : ℤ) := by
      rw [hdZ', hq'cast, ← h3]; omega
    have hsE : (span (translate (t₁ - t₂) ((χ'.ω.translate t₂).compose V₁)) : ℤ) =
        ((k + b : ℕ) : ℤ) * ((χ'.ω.translate t₂).period * ((μ₂.period.toNat : ℕ) : ℤ)) +
          ((χ₂.ω.width : ℕ) : ℤ) := by
      rw [← hEcomp, H.span_E', hdZ', hq'cast, ← h3]; push_cast; ring
    have hQ' : ResidueQuotient (translate (t₁ - t₂) ((χ'.ω.translate t₂).compose V₁))
        ((χ'.ω.translate t₂).period * ((μ₂.period.toNat : ℕ) : ℤ)) ρ J := by
      rw [← hEcomp, hdZ', hq'cast, ← h3]; exact hQ
    have hfc := class_force (ω := χ'.ω.translate t₂) (A := V₁) (J := J) hζ₂ hV₁ hJc
      hk.hasPhases hk.case_ab hd2' (q' := μ₂.period.toNat) (R := k + b) hq'pos hR2 hsJ hm hρ0 hρq
      (t₁ - t₂) (u := (χ₂.ω.width : ℤ)) (by exact_mod_cast hw)
      (by rw [hdZ', hq'cast, ← h3]; omega) hsE hQ'
    rw [hdZ'] at hfc
    have hρdec : ρ = χ'.ω.period * (ρ / χ'.ω.period) + σz := by
      have := Int.emod_add_mul_ediv ρ χ'.ω.period
      rw [hfc] at this; linarith
    have hρ''0 : 0 ≤ ρ / χ'.ω.period := Int.ediv_nonneg hρ0 hdpos'.le
    have hρ''w : ρ / χ'.ω.period ≤ μ₂.width := by
      by_contra hcon
      have hcon' := not_le.1 hcon
      have h1 : ((μ₂.width : ℤ) + 1) ≤ ρ / χ'.ω.period := by omega
      have h2 := mul_le_mul_of_nonneg_left h1 hdpos'.le
      nlinarith
    have hQd : ResidueQuotient χ₁.ω.E (χ'.ω.period * μ₂.period)
        (χ'.ω.period * (ρ / χ'.ω.period) + σz) J := by
      rw [← h3, ← hρdec]; exact hQ
    have hVQ := residueQuotient_decompose hdpos' hA hQd
    have hFWd : FirstWin V₁' V₂' μ₂.period :=
      firstWin_descend hdpos' hσz0 hσzd' hA hU (by rw [← h3]; exact hFW)
    have := hmu _ hρ''0 hρ''w hVQ hFWd
    rw [hρdec, this, hτ]
  have hkind_trans : ∀ (σz : ℤ) (V₁' : Diagram),
      ResidueQuotient ((χ'.ω.translate t₂).compose V₁) (χ'.ω.translate t₂).period σz V₁' →
      ResidueQuotient χ₁.ω.E χ'.ω.period σz V₁' := by
    intro σz V₁' h1
    rw [MarkedInner.compose_translate, hdZ'] at h1
    rw [hE₁]
    exact ⟨fun x => by rw [mem_betaX_translate hXc, ← mem_betaX_translate hXc t₂]; exact h1.1 x,
      fun y => by rw [mem_betaY_translate hXc, ← mem_betaY_translate hXc t₂]; exact h1.2 y⟩
  have hkind_transU : ∀ (σz : ℤ) (V₂' : Diagram),
      ResidueQuotient ((χ'.ω.translate t₂).compose V₂) (χ'.ω.translate t₂).period σz V₂' →
      ResidueQuotient χ₂.ω.E χ'.ω.period σz V₂' := by
    intro σz V₂' h1
    rw [hdZ', ← hE₂'] at h1; exact h1
  rcases hcases with ⟨hζσ, hμσ⟩ | ⟨hζσ, hB1 | ⟨hμσ, hμW⟩⟩
  · -- both ordinary-(a)
    have hA := hkind_trans σz V₁ (residueQuotient_coinA hζσ hV₁)
    have hU := hkind_transU σz V₂ (residueQuotient_coinA hζσ hV₂)
    refine finish V₁ V₂ σz τ' (CoinKind.of_coinA hζσ) hτ hA hU ?_
    intro ρ'' h0 h1 hq hfw
    exact IH _ _ k b hnew hsmall τ' hμσ
      (by show FirstWin μ₁.E μ₂.E μ₂.period; rw [hR₁.inner, hR₂.inner]; exact hfw)
      ρ'' J hJc hsJ h0 (by exact h1)
      (by change ResidueQuotient μ₁.E μ₂.period ρ'' J; rwa [hR₁.inner])
  · -- both ordinary-(b): antitranspose the pair of quotient charts
    have hA := hkind_trans σz _ (residueQuotient_coinB hζσ hV₁)
    have hU := hkind_transU σz _ (residueQuotient_coinB hζσ hV₂)
    have hμ₂W : μ₂.W.Nonempty := hB1.2.1
    have hμ₂wpos : 0 < μ₂.width := by
      have := MarkedInner.IsLegalNonempty.width_pos ⟨hR₂.legal, hμ₂W⟩
      have e : μ₂.widthZ = (μ₂.width : ℤ) := rfl
      omega
    have hμ₁W : μ₁.W.Nonempty := by
      by_contra hc
      have h0 := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hc)
      have : (0 : ℤ) < b * μ₂.period + μ₂.width := by
        have : (0 : ℤ) < μ₂.width := by exact_mod_cast hμ₂wpos
        have : (0 : ℤ) ≤ b * μ₂.period := by positivity
        omega
      rw [← hwid, h0] at this
      simp at this
    have hpar₁ : (⟨γ₁ χ₁.D, μ₁⟩ : Chart).at.parent = antitranspose (μ₁.compose (γ₁ χ₁.D)) :=
      (MarkedInner.antitranspose_compose_of_isLegal hR₁.legal hD₁).symm
    have hpar₂ : (⟨γ₂ χ₂.D, μ₂⟩ : Chart).at.parent = antitranspose (μ₂.compose (γ₂ χ₂.D)) :=
      (MarkedInner.antitranspose_compose_of_isLegal hR₂.legal hD₂).symm
    have hat : QuotientHyp n (⟨γ₁ χ₁.D, μ₁⟩ : Chart).at (⟨γ₂ χ₂.D, μ₂⟩ : Chart).at k b := by
      refine ⟨hproper₁.at hμ₁W, hproper₂.at hμ₂W, ?_, ?_, ?_, H.hk, ?_, H.hb, ?_⟩
      · rw [hpar₁, card_antitranspose]; exact harea.le
      · rw [hpar₁, hpar₂, cellSchur_antitranspose, cellSchur_antitranspose, hXY]
      · rw [hpar₁]
        exact fullFibers_of_below hJ (isConnectedSkew_antitranspose hX)
          (by rw [card_antitranspose]; exact harea)
      · rw [Chart.at_period, Chart.at_period]; exact hper
      · change ((μ₁.anti).width : ℤ) = b * (⟨γ₂ χ₂.D, μ₂⟩ : Chart).at.period + (μ₂.anti).width
        rw [MarkedInner.width_anti, MarkedInner.width_anti, Chart.at_period]
        exact hwid
    have hsmall' : (⟨γ₂ χ₂.D, μ₂⟩ : Chart).at.period.toNat < χ₂.period.toNat := by
      rw [Chart.at_period]; exact hsmall
    refine finish (antitranspose V₁) (antitranspose V₂) σz τ' (CoinKind.of_coinB hζσ) hτ hA hU ?_
    intro ρ'' h0 h1 hq hfw
    refine IH _ _ k b hat hsmall' τ' hB1.anti ?_ ρ'' J hJc hsJ h0 ?_ ?_
    · show FirstWin (antitranspose μ₁.E) (antitranspose μ₂.E) μ₂.anti.period
      rw [MarkedInner.period_anti, hR₁.inner, hR₂.inner]; exact hfw
    · change ρ'' ≤ ((μ₂.anti.width : ℕ) : ℤ)
      rw [MarkedInner.width_anti]; exact h1
    · change ResidueQuotient (antitranspose μ₁.E) μ₂.anti.period ρ'' J
      rwa [MarkedInner.period_anti, hR₁.inner]
  · -- `ζ` ordinary-(b), `μ` empty
    have hA := hkind_trans σz _ (residueQuotient_coinB hζσ hV₁)
    have hU := hkind_transU σz _ (residueQuotient_coinB hζσ hV₂)
    refine finish (antitranspose V₁) (antitranspose V₂) σz τ' (CoinKind.of_coinB hζσ) hτ hA hU ?_
    intro ρ'' h0 h1 _ _
    have hμw0 : μ₂.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hμW
    have := hμσ.phase_zero hμw0
    rw [hμw0] at h1; push_cast at h1; omega

/-- **The recursive step, with the fresh minimum placed through `ζ` or its half-turn.**  A chart of
the first parent through the half-turn `ζ*` forces, by the first window, `ζ* = ζ` up to
translation (`rotate_translate_of_firstWin`), so the chart can be replaced by one through `ζ`. -/
theorem posUniq_recurse {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart}
    {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b) (hw : 0 < χ₂.ω.width)
    (IH : ∀ (χ₁' χ₂' : Chart) (k' b' : ℕ), QuotientHyp n χ₁' χ₂' k' b' →
      χ₂'.period.toNat < χ₂.period.toNat → PosUniq χ₁' χ₂' k' b')
    {ψ χ' : Chart} (hχ' : χ'.IsSourceMinimal χ₂.parent) (hψ : ψ.IsProperLegal)
    (hc : ψ.IsChartOf χ₁.parent) (hω : ψ.ω = χ'.ω ∨ ψ.ω = χ'.ω.rotate)
    (hd : χ'.period.toNat ∣ χ₂.period.toNat) (hlt : χ'.period.toNat < χ₂.period.toNat) :
    PosUniq χ₁ χ₂ k b := by
  rcases hω with hω | hrot
  · exact posUniq_recurse_core hJ H hw IH hχ' hψ hc hω hd hlt
  intro σ hσ hFW
  have hζ : χ'.ω.IsLegal := hχ'.1.2.2.2
  have hd2 : 2 ≤ χ'.period.toNat := hχ'.1.two_le_period
  have hdZ : (χ'.period.toNat : ℤ) = χ'.period := hχ'.1.period_toNat
  have hqZ : (χ₂.period.toNat : ℤ) = χ₂.period := H.proper₂.period_toNat
  have hpZ : (χ₁.period.toNat : ℤ) = χ₁.period := H.proper₁.period_toNat
  have hdvdq : χ'.period ∣ χ₂.period := by
    rw [← hdZ, ← hqZ]; exact Int.natCast_dvd_natCast.mpr hd
  have hdvdp : χ'.period ∣ χ₁.period := by
    rw [H.period]; exact Dvd.dvd.mul_left hdvdq _
  have hltq : χ'.period < χ₂.period := by
    rw [← hdZ, ← hqZ]; exact_mod_cast hlt
  have hltp : χ'.period < χ₁.period := by
    rw [H.period]; have := H.hk; have : (0 : ℤ) < χ'.period := by omega
    nlinarith
  have hψp : ψ.period = χ'.period := by
    unfold Chart.period; rw [hrot]; exact MarkedInner.period_rotate _
  obtain ⟨V₁, t₁, hV₁, hV₁2, hE₁, -, -⟩ :=
    gluing_divisible hψ H.proper₁ hc ⟨0, (SkewGluing.translate_zero).symm⟩ (hψp ▸ hltp)
      (hψp ▸ hdvdp)
  obtain ⟨V₂, t₂, hV₂, hV₂2, hE₂, ⟨μ₂, γ₂, hR₂⟩, -⟩ :=
    gluing_divisible hχ'.1 H.proper₂ hχ'.2.1 ⟨0, (SkewGluing.translate_zero).symm⟩ hltq hdvdq
  have hζ₂ : (χ'.ω.translate t₂).IsLegal := MarkedInner.isLegal_translate t₂ hζ
  have hE₂' : χ₂.ω.E = (χ'.ω.translate t₂).compose V₂ := by
    rw [hE₂]; exact (MarkedInner.compose_translate t₂ V₂ χ'.ω).symm
  have hdZ' : (χ'.ω.translate t₂).period = χ'.ω.period := MarkedInner.period_translate _ _
  have hd2' : 2 ≤ (χ'.ω.translate t₂).period := by
    rw [hdZ']; change 2 ≤ χ'.period; omega
  obtain ⟨σz, τ', -, hcases⟩ := phaseClosure_ab hζ₂ hd2' hV₂ hE₂' hR₂ hσ hw
  have hk : CoinKind (χ'.ω.translate t₂) σz := by
    rcases hcases with ⟨hζσ, -⟩ | ⟨hζσ, -⟩
    · exact CoinKind.of_coinA hζσ
    · exact CoinKind.of_coinB hζσ
  have hk' := kind_of_translate hk
  obtain ⟨u, hu⟩ := rotate_translate_of_firstWin hζ hk' hV₁ hV₂
    (by rw [hE₁, hrot]) hE₂ (by change χ'.period ≤ χ₂.period; omega) hFW
  have hψ₂ : Chart.IsProperLegal (⟨ψ.D, χ'.ω⟩ : Chart) :=
    ⟨hψ.1, hψ.2.1, hχ'.1.2.2.1, hζ⟩
  have hc₂ : Chart.IsChartOf (⟨ψ.D, χ'.ω⟩ : Chart) χ₁.parent := by
    obtain ⟨t₀, ht₀⟩ := hc
    refine ⟨t₀ + u, ?_⟩
    rw [ht₀]
    change translate t₀ (ψ.ω.compose ψ.D) = translate (t₀ + u) (χ'.ω.compose ψ.D)
    rw [hrot, hu, MarkedInner.compose_translate, SkewGluing.translate_translate]
  exact posUniq_recurse_core hJ H hw IH hχ' hψ₂ hc₂ rfl hd hlt σ hσ hFW

/-- **The induction of `prop:class-quotient` for the residue phase.** -/
theorem posUniq_aux {n : ℕ} (hJ : JointBelow n) :
    ∀ q : ℕ, ∀ (χ₁ χ₂ : Chart) (k b : ℕ), QuotientHyp n χ₁ χ₂ k b →
      χ₂.period.toNat = q → PosUniq χ₁ χ₂ k b := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro χ₁ χ₂ k b H hq
  by_cases hw0 : χ₂.ω.width = 0
  · intro σ hσ hFW ρ J hJc hsJ hρ0 hρw hQ
    have h1 := hσ.phase_zero hw0
    rw [hw0] at hρw
    have : ρ ≤ 0 := by exact_mod_cast hρw
    omega
  have hw : 0 < χ₂.ω.width := Nat.pos_of_ne_zero hw0
  have IH : ∀ (χ₁' χ₂' : Chart) (k' b' : ℕ), QuotientHyp n χ₁' χ₂' k' b' →
      χ₂'.period.toNat < χ₂.period.toNat → PosUniq χ₁' χ₂' k' b' :=
    fun χ₁' χ₂' k' b' H' hlt => ih _ (hq ▸ hlt) χ₁' χ₂' k' b' H' rfl
  have hFconn : IsConnectedSkew χ₁.parent := H.proper₁.2.2.2.isConnectedSkew_compose H.proper₁.1
  have hHconn : IsConnectedSkew χ₂.parent := H.proper₂.2.2.2.isConnectedSkew_compose H.proper₂.1
  have hq0 : 0 < χ₂.period.toNat := by have := H.proper₂.two_le_period; omega
  have place : ∀ (ζ : MarkedInner), ζ.IsLegal → 2 ≤ ζ.E.card → ∀ Q : Lambda,
      χ₁.parent ∈ fiberClass cellSchur ζ Q →
      (∀ ψ : Chart, ψ.IsProperLegal → ψ.IsChartOf χ₁.parent → (ψ.ω = ζ ∨ ψ.ω = ζ.rotate) →
        PosUniq χ₁ χ₂ k b) → PosUniq χ₁ χ₂ k b := by
    intro ζ hζ hζE Q hF K
    obtain ⟨ψ, hψ, hc, hor, -⟩ := exists_chart_of_mem_fiberClass hζ hζE hF
    exact K ψ hψ hc hor
  by_cases hline : LineInner χ₂.ω
  · obtain ⟨ψ, hψ, hω, -, hc⟩ := Chart.IsProperLegal.exists_chart_of_line H.proper₂ hline
      hFconn.1 H.schur
    exact posUniq_direct H hψ hc (Or.inl hω)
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
        (fun ψ hψ hc hω => posUniq_direct H hψ hc hω)
    · exact place χ'.ω hχ'.1.2.2.2 hχ'.1.2.2.1 _ (hmem χ' hχ')
        (fun ψ hψ hc hω => posUniq_recurse hJ H hw IH hχ' hψ hc hω hd hlt)

/-- **The residue phase of a coincident quotient is the phase of the supplied mark.** -/
theorem posUniq {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart} {k b : ℕ}
    (H : QuotientHyp n χ₁ χ₂ k b) : PosUniq χ₁ χ₂ k b :=
  posUniq_aux hJ _ χ₁ χ₂ k b H rfl

end SkewRibbonPeriod
