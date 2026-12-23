-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosureAssemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosureAssemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosureAssemble.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PhaseClosureRecurse
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientAssemble

/-!
# The offset residue identities of the source lists at a positive coincident mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): `PositiveResidueLists`,
unconditionally.

The induction on the period (`posQuotAB`), the offset data of an ordinary-(a) positive coincident
mark (`positivePhaseDataAB`), its case-(b) form by antitransposing the whole comparison
(`positivePhaseDataAB_b`), and the assembly (`positiveResidueLists_ab`), with the corrected phase
closure `phaseClosure_ab` in place of the assumption `PhaseClosure`, which is false when a
case-(b) fresh minimum reassociates with a case-(b) or empty quotient mark
(`scripts/check_phase_closure_cases.py`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- The induction of `prop:class-quotient`, on the period of the second chart, at a coincident
fine mark. -/
theorem posQuotAB_aux {n : ℕ} (hJ : JointBelow n) :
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
        (fun χ₁₀ H₀ ψ hψ hc hω => posQuotAB_recurse hJ H₀ hw IH hχ' hψ hc hω hd hlt)

/-- **The class quotient on the source lists at a coincident fine mark.** -/
theorem posQuotAB {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart} {k b : ℕ}
    (H : QuotientHyp n χ₁ χ₂ k b) : PosQuot χ₁ χ₂ k b :=
  posQuotAB_aux hJ _ χ₁ χ₂ k b H rfl

/-- **The offset data of an ordinary-(a) positive coincident mark.**  The core charts of the two
parents satisfy the hypotheses of `prop:class-quotient` with a coincident core mark of the same
period, width and phases (`core_chart_coin_phases`); `posQuotAB` gives the residue quotient of the
core of `E`, and `exists_section_diagram_rho` restores the common betas. -/
theorem positivePhaseDataAB {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    {k b u : ℕ} (hJB : JointBelow n) (hn : F.card = n) (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hs : cellSchur F = cellSchur H) (hk : 2 ≤ k) (hp : χ.period = k * χ'.period)
    (hw : χ.ω.width = b * χ'.period.toNat + u) (hu' : χ'.ω.width = u) (hbk : b < k)
    (huq : u < χ'.period.toNat) (hu : 0 < u) (hca : χ'.ω.case = .a)
    (hcoin : ∃ s, χ'.ω.IsPhases s s) :
    ∃ (τ : ℕ) (J : Diagram), PositivePhaseData χ.ω.E χ'.period.toNat u (k + b) τ J := by
  have hFc : IsConnectedSkew F := connected_of_isChartOf hχ hF
  have hHc : IsConnectedSkew H := connected_of_isChartOf hχ' hH
  have hηl : χ'.ω.IsLegal := hχ'.2.2.2
  have hWne : χ'.ω.W.Nonempty := by
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    omega
  have hl : χ'.ω.IsLegalNonempty := ⟨hηl, hWne⟩
  obtain ⟨s, hph⟩ := hcoin
  have hCspan : 2 ≤ span χ'.D := two_le_span_of_two_le_card hχ'.1 hχ'.2.1
  obtain ⟨ψ', h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩ :=
    core_chart_coin_phases hl hχ'.1 hCspan hca hph rfl
  have hcoreH : coreDiagram H = coreDiagram χ'.parent := by
    obtain ⟨tH, htH⟩ := hH
    rw [htH]; exact coreDiagram_translate (connected_of_chart_parent hχ') tH
  have hψ'H : ψ'.IsChartOf (coreDiagram H) := by
    obtain ⟨t, ht⟩ := h2'
    exact ⟨t, by rw [hcoreH]; exact ht⟩
  obtain ⟨ψ, hψ, hψF, hψp, hψw, -, ⟨uE, huE⟩⟩ := core_chart_of_any hχ
  have hcoreF : coreDiagram F = coreDiagram χ.parent := by
    obtain ⟨tF, htF⟩ := hF
    rw [htF]; exact coreDiagram_translate (connected_of_chart_parent hχ) tF
  rw [← hcoreF] at hψF
  have hsc : cellSchur (coreDiagram F) = cellSchur (coreDiagram H) :=
    cellSchur_coreDiagram_eq hFc hHc hs
  have hpar : ∀ {X : Diagram} {φ : Chart}, φ.IsChartOf X → cellSchur φ.parent = cellSchur X := by
    intro X φ hφ
    obtain ⟨t, rfl⟩ := hφ
    rw [cellSchur_translate]
  have hcardpar : ψ.parent.card = n := by
    obtain ⟨t, ht⟩ := hψF
    have h1 := congrArg Finset.card ht
    rw [card_coreDiagram hFc, SkewGluing.card_translate] at h1
    omega
  have hzF := zeroFreeDiagram_coreDiagram hFc
  have hcardF : (coreDiagram F).card = n := by rw [card_coreDiagram hFc]; exact hn
  have hfull : FullFibers (cellSchur ψ.parent) := by
    rw [hpar hψF]
    have hroot : HasProperChart (coreDiagram F) := ⟨ψ, hψ, hψF⟩
    rcases core_full (by rw [hcardF]; exact hJB) hzF with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd hroot hno
    · exact fullFibers_of_fullFiberClass (coreDiagram_isConnectedSkew hFc) h hroot
  have hq0 : 0 < χ'.period := hηl.period_pos
  have hψ'per : ψ'.period = χ'.period := h3'
  have hqZ : (χ'.period.toNat : ℤ) = χ'.period := hχ'.period_toNat
  have hQ : QuotientHyp n ψ ψ' k b := by
    refine ⟨hψ, h1', hcardpar.le, by rw [hpar hψF, hpar hψ'H]; exact hsc, hfull, hk,
      by rw [hψp, hψ'per]; exact hp, hbk, ?_⟩
    rw [hψw, hψ'per, hw, h6', hu']
    push_cast
    rw [hqZ]
  have hcoin : CoinA ψ'.ω s := ⟨h1'.2.2.2, Or.inr ⟨h5', h4', h9'⟩⟩
  obtain ⟨ρ, J₀, hJ₀, hsJ₀, -, hr, hq⟩ := posQuotAB hJB hQ s hcoin
  have hψ'w : 0 < ψ'.ω.width := by rw [h6', hu']; exact hu
  obtain ⟨hρ0, hρu⟩ := hr hψ'w
  rw [h6', hu'] at hρu
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  have hcore : ResidueQuotient (coreDiagram χ.ω.E) (χ'.period.toNat : ℤ) ρ J₀ := by
    have hC := coreDiagram_isConnectedSkew hE
    rw [huE] at hq
    rw [hqZ, ← hψ'per]
    exact ⟨fun x => by rw [← mem_betaX_translate hC uE]; exact hq.1 x,
      fun y => by rw [← mem_betaY_translate hC uE]; exact hq.2 y⟩
  have hspan : (span χ.ω.E : ℤ) = (k + b : ℕ) * χ'.period.toNat + u := by
    have h1 := hQ.span_E'
    have h2 : span ψ.ω.E = span χ.ω.E := by
      rw [huE, span_translate, span_coreDiagram hE]
    rw [h2, hψ'per, h6', hu'] at h1
    rw [h1, hqZ]; push_cast; ring
  have hqpos : 0 < χ'.period.toNat := by omega
  obtain ⟨J, hJc, hJs, hJq⟩ := exists_section_diagram_rho hqpos hJ₀ hsJ₀ hE hspan hρ0 hρu huq hcore
  refine ⟨ρ.toNat, J, ⟨by omega, by omega, huq, hJc, hJs, ?_⟩⟩
  rw [show ((ρ.toNat : ℕ) : ℤ) = ρ by omega]
  exact hJq

/-- **Case (b), by antitransposing the whole comparison.** -/
theorem positivePhaseDataAB_b {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    {k b u : ℕ} (hJB : JointBelow n) (hn : F.card = n) (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hs : cellSchur F = cellSchur H) (hk : 2 ≤ k) (hp : χ.period = k * χ'.period)
    (hw : χ.ω.width = b * χ'.period.toNat + u) (hu' : χ'.ω.width = u) (hbk : b < k)
    (huq : u < χ'.period.toNat) (hu : 0 < u) (hcb : χ'.ω.case = .b)
    (hcoin : ∃ s, χ'.ω.IsPhases s s) :
    ∃ (τ : ℕ) (J : Diagram), PositivePhaseData χ.ω.E χ'.period.toNat u (k + b) τ J := by
  obtain ⟨s, hph⟩ := hcoin
  have hηl : χ'.ω.IsLegal := hχ'.2.2.2
  have hl : χ'.ω.IsLegalNonempty := ⟨hηl, by
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    omega⟩
  have hWχ : χ.ω.W.Nonempty := by
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    omega
  have hperiod : χ'.at.period = χ'.period := Chart.at_period χ'
  obtain ⟨τ, J, hpd⟩ := positivePhaseDataAB (F := antitranspose F) (H := antitranspose H)
    (χ := χ.at) (χ' := χ'.at) (k := k) (b := b) (u := u) hJB
    (by rw [card_antitranspose]; exact hn) (hχ.at hWχ) (hχ'.at hl.2)
    (FoldSupplied.at_chartOf hχ hF) (FoldSupplied.at_chartOf hχ' hH)
    (by rw [cellSchur_antitranspose, cellSchur_antitranspose, hs])
    hk (by rw [Chart.at_period, Chart.at_period]; exact hp)
    (by rw [hperiod]; change (χ.ω.anti).width = _; rw [MarkedInner.width_anti]; exact hw)
    (by change (χ'.ω.anti).width = u; rw [MarkedInner.width_anti]; exact hu') hbk
    (by rw [hperiod]; exact huq) hu
    (by change χ'.ω.anti.case = .a; rw [MarkedInner.anti_case, hcb]; rfl)
    ⟨s, hl.isPhases_anti hph⟩
  rw [hperiod] at hpd
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  have hq0 : 0 < χ'.period.toNat := by omega
  have hqZ : (χ'.period.toNat : ℤ) = χ'.period := hχ'.period_toNat
  have hspan : (span χ.ω.E : ℤ) = (k + b) * (χ'.period.toNat : ℤ) + u := by
    have h1 : (span χ.ω.E : ℤ) = χ.period + χ.ω.width := hχ.2.2.2.1.span_eq
    have hw' : (χ.ω.width : ℤ) = b * (χ'.period.toNat : ℤ) + u := by exact_mod_cast hw
    rw [h1, hp, hw', hqZ]; push_cast; ring
  obtain ⟨hτ0, hτu, huq', hJc, hJs, hq⟩ := hpd
  refine ⟨τ, antitranspose J, hτ0, hτu, huq', isConnectedSkew_antitranspose hJc, ?_, ?_⟩
  · rw [span_antitranspose]; exact hJs
  · have hV : IsConnectedSkew (antitranspose χ.ω.E) := isConnectedSkew_antitranspose hE
    have h := residueQuotient_antitranspose (V := χ.at.ω.E) (J := J) (q := (χ'.period.toNat : ℤ))
      (ρ := τ) (w := u) (R := k + b) (by exact hV) hJc (by change (span (antitranspose χ.ω.E) : ℤ) = _; rw [span_antitranspose]; exact hspan)
      hJs (by exact_mod_cast hq0) (by exact_mod_cast hτ0) (by exact_mod_cast hτu)
      (by exact_mod_cast huq') hq
    change ResidueQuotient (antitranspose (antitranspose χ.ω.E)) _ _ _ at h
    rwa [antitranspose_antitranspose] at h

/-- **The offset residue identities at a positive coincident mark**, from the phases of a
reassociation (`PhaseClosure`). -/
theorem positiveResidueLists_ab : PositiveResidueLists := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨hJ, -, hn, -⟩ := hset
  obtain ⟨hχ, hχ', hF, hH, hs, -, -, hk, hp, hw, hu', hbk, huq⟩ := hyp
  obtain ⟨hl, s, hph⟩ := coincident_of_not_distinct hχ'.2.2.2 (by rw [hu']; exact hu) hdist
  have key : ∃ (τ : ℕ) (J : Diagram),
      PositivePhaseData χ.ω.E χ'.period.toNat u (k + b) τ J := by
    rcases case_of_coincident hl hph with hca | hcb
    · exact positivePhaseDataAB hJ.toJointBelow hn hχ hχ' hF hH hs hk hp hw hu' hbk huq hu
        hca ⟨s, hph⟩
    · exact positivePhaseDataAB_b hJ.toJointBelow hn hχ hχ' hF hH hs hk hp hw hu' hbk huq
        hu hcb ⟨s, hph⟩
  obtain ⟨τ, J, h⟩ := key
  rw [← hR] at h
  exact ⟨τ, J, h⟩

end SkewRibbonPeriod
