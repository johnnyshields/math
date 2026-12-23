-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosureRecurse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosureRecurse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosureRecurse.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PhaseClosureResidue
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientLists

/-!
# The class quotient at a coincident mark, with the corrected phase closure

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`), with the induction of
`prop:class-quotient`.

The recursive step of `posQuot_recurse` with `phaseClosure_ab` in place of `PhaseClosure`: the fresh
minimum `ζ` is ordinary-(a) or ordinary-(b) coincident.  In case (b) the residue quotient of
`ζ ∘ V` is the antitransposition `AT(V)` (`residueQuotient_coinB`); with the quotient mark `μ`
ordinary-(b) coincident the antitransposed pair of quotient charts carries the induction, and with
`μ` empty the antitransposition at phase zero (`residueQuotient_antitranspose_zero`) does.

**Differs from the paper's route.**  The paper takes `ζ` and `μ` ordinary-(a) coincident; a
case-(b) minimum with a case-(b) or empty quotient mark also reassociates to an ordinary-(a)
coincident mark (`scripts/check_phase_closure_cases.py`), and the recursion handles it by
antitransposing.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem posQuotAB_recurse {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart}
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
  have hdZ' : (χ'.ω.translate t₂).period = χ'.ω.period := MarkedInner.period_translate _ _
  have hd2' : 2 ≤ (χ'.ω.translate t₂).period := by
    rw [hdZ']; change 2 ≤ χ'.period; omega
  obtain ⟨σz, τ', hτ, hcases⟩ := phaseClosure_ab hζ₂ hd2' hV₂ hE₂' hR₂ hσ hw
  rw [hdZ'] at hτ
  have hXc : IsConnectedSkew (χ'.ω.compose V₁) := hζ.isConnectedSkew_compose hV₁
  have h3 : χ₂.period = χ'.ω.period * μ₂.period := by
    unfold Chart.period at *; rw [pp₂]
  have hw2 : (χ₂.ω.width : ℤ) = χ'.ω.period * μ₂.width + χ'.ω.width := ww₂
  have hwpos : (0 : ℤ) < χ₂.ω.width := by exact_mod_cast hw
  have hζσ' : (χ'.ω.translate t₂).width = χ'.ω.width := MarkedInner.width_translate _ _
  have fin : ∀ (ρ' σz : ℤ) (J : Diagram), IsConnectedSkew J → span J = k + b →
      (μ₂.width = 0 → ρ' = 0) → (0 < μ₂.width → 0 < ρ' ∧ ρ' < μ₂.width) →
      (χ'.ω.width = 0 → σz = 0) → (0 < χ'.ω.width → 0 < σz ∧ σz < χ'.ω.width) →
      ResidueQuotient χ₁.ω.E (χ'.ω.period * μ₂.period) (χ'.ω.period * ρ' + σz) J →
      ∃ (ρ : ℤ) (J : Diagram), IsConnectedSkew J ∧ span J = k + b ∧
        (χ₂.ω.width = 0 → ρ = 0) ∧ (0 < χ₂.ω.width → 0 < ρ ∧ ρ < χ₂.ω.width) ∧
        ResidueQuotient χ₁.ω.E χ₂.period ρ J := by
    intro ρ' σz J hJ hs hρ0 hρr hσ0 hσr hC
    refine ⟨χ'.ω.period * ρ' + σz, J, hJ, hs, fun h0 => absurd h0 hw.ne', fun _ => ?_, by rw [h3]; exact hC⟩
    exact phase_range_comp (d := χ'.ω.period) (wm := μ₂.width) (wz := χ'.ω.width) hdpos hw2 hwpos
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (fun h => hρ0 (by exact_mod_cast h))
      (fun h => hρr (by exact_mod_cast h)) (fun h => hσ0 (by exact_mod_cast h))
      (fun h => hσr (by exact_mod_cast h))
  have bpre : CoinB (χ'.ω.translate t₂) σz →
      ResidueQuotient χ₁.ω.E χ'.ω.period σz (antitranspose V₁) ∧
      (χ'.ω.width = 0 → σz = 0) ∧ (0 < χ'.ω.width → 0 < σz ∧ σz < χ'.ω.width) := by
    intro hζσ
    refine ⟨?_, ?_, ?_⟩
    · have h1 := residueQuotient_coinB hζσ hV₁
      rw [MarkedInner.compose_translate, hdZ'] at h1
      rw [hE₁]
      exact ⟨fun x => by rw [mem_betaX_translate hXc, ← mem_betaX_translate hXc t₂]; exact h1.1 x,
        fun y => by rw [mem_betaY_translate hXc, ← mem_betaY_translate hXc t₂]; exact h1.2 y⟩
    · intro h0
      exfalso
      have h5 := MarkedInner.IsLegalNonempty.width_pos ⟨hζ₂, hζσ.2.1⟩
      have e : (χ'.ω.translate t₂).widthZ = ((χ'.ω.translate t₂).width : ℤ) := rfl
      rw [hζσ', h0] at e
      simp at e
      omega
    · intro h0
      have := hζσ.phase_range (by rw [hζσ']; exact h0)
      rwa [hζσ'] at this
  have hμ₂q : 0 < μ₂.period := hμ₂pos
  rcases hcases with ⟨hζσ, hμσ⟩ | ⟨hζσ, hB1 | ⟨hμσ, hμW⟩⟩
  · -- both ordinary-(a)
    obtain ⟨ρ', J₁, hJ₁, hs₁, hρ0, hρr, hRQ⟩ := IH _ _ k b hnew hsmall τ' hμσ
    have hA : ResidueQuotient χ₁.ω.E χ'.ω.period σz V₁ := by
      have h1 := residueQuotient_coinA hζσ hV₁
      rw [MarkedInner.compose_translate, hdZ'] at h1
      rw [hE₁]
      exact ⟨fun x => by rw [mem_betaX_translate hXc, ← mem_betaX_translate hXc t₂]; exact h1.1 x,
        fun y => by rw [mem_betaY_translate hXc, ← mem_betaY_translate hXc t₂]; exact h1.2 y⟩
    have hB : ResidueQuotient V₁ μ₂.period ρ' J₁ := by
      change ResidueQuotient μ₁.E μ₂.period ρ' J₁ at hRQ
      rwa [hR₁.inner] at hRQ
    have hσ0 : χ'.ω.width = 0 → σz = 0 := fun h0 => hζσ.phase_zero (by rw [hζσ', h0])
    have hσr : 0 < χ'.ω.width → 0 < σz ∧ σz < χ'.ω.width := fun h0 => by
      have := hζσ.phase_range (by rw [hζσ']; exact h0)
      rwa [hζσ'] at this
    exact fin ρ' σz J₁ hJ₁ hs₁ (fun h => hρ0 (by exact_mod_cast h))
      (fun h => hρr (by exact_mod_cast h)) hσ0 hσr
      (ResidueQuotient.compose (d := χ'.ω.period) hdpos.ne' hA hB)
  · -- both ordinary-(b): antitranspose the pair of quotient charts
    obtain ⟨hA, hσ0, hσr⟩ := bpre hζσ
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
    obtain ⟨ρ', J₁, hJ₁, hs₁, hρ0, hρr, hRQ⟩ := IH _ _ k b hat hsmall' τ' hB1.anti
    have hB : ResidueQuotient (antitranspose V₁) μ₂.period ρ' J₁ := by
      change ResidueQuotient (antitranspose μ₁.E) μ₂.anti.period ρ' J₁ at hRQ
      rwa [MarkedInner.period_anti, hR₁.inner] at hRQ
    exact fin ρ' σz J₁ hJ₁ hs₁
      (fun h => hρ0 (by change μ₂.anti.width = 0; rw [MarkedInner.width_anti]; exact_mod_cast h))
      (fun h => by
        have := hρr (by change 0 < μ₂.anti.width; rw [MarkedInner.width_anti]; exact_mod_cast h)
        change _ ∧ _ < ((μ₂.anti.width : ℕ) : ℤ) at this
        rwa [MarkedInner.width_anti] at this)
      hσ0 hσr (ResidueQuotient.compose (d := χ'.ω.period) hdpos.ne' hA hB)
  · -- `ζ` ordinary-(b), `μ` empty
    obtain ⟨hA, hσ0, hσr⟩ := bpre hζσ
    obtain ⟨ρ', J₁, hJ₁, hs₁, hρ0, hρr, hRQ⟩ := IH _ _ k b hnew hsmall τ' hμσ
    have hμw0 : μ₂.width = 0 := MarkedInner.width_eq_zero_of_eq_empty hμW
    have hρ'0 : ρ' = 0 := hρ0 (by exact_mod_cast hμw0)
    have hB : ResidueQuotient V₁ μ₂.period 0 J₁ := by
      change ResidueQuotient μ₁.E μ₂.period ρ' J₁ at hRQ
      rw [hρ'0, hR₁.inner] at hRQ
      exact hRQ
    have hspV : (span V₁ : ℤ) = (k + b : ℕ) * μ₂.period := by
      have h1 := hR₁.legal.1.span_eq
      rw [hR₁.inner] at h1
      have h2 : (μ₁.width : ℤ) = b * μ₂.period := by rw [hwid, hμw0]; simp
      have h3 : μ₁.period = k * μ₂.period := hper
      rw [h1, h2, h3]; push_cast; ring
    have hB' := residueQuotient_antitranspose_zero hV₁ hJ₁ hspV hs₁ hμ₂pos hB
    refine fin 0 σz (antitranspose J₁) (isConnectedSkew_antitranspose hJ₁)
      (by rw [span_antitranspose]; exact hs₁) (fun _ => rfl)
      (fun h => absurd (by exact_mod_cast hμw0 : μ₂.width = 0) (by omega)) hσ0 hσr ?_
    have := ResidueQuotient.compose (d := χ'.ω.period) hdpos.ne' hA hB'
    simpa using this

end SkewRibbonPeriod

