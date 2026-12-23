-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientResidue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientResidue.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientLists
import SkewRibbonPeriod.Aligned.LiftSection.PositiveSectionAssemble
import SkewRibbonPeriod.Aligned.LiftSection.SectionResidue
import SkewRibbonPeriod.Reduction.CoreCoinPhases

/-!
# The offset residue identities of the source lists at an ordinary-(a) coincident mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): "Put
`Z_E = X_E ∩ Y_E` and `Z_ρ = {(z - ρ)/q : z ∈ Z_E, z ≡ ρ (mod q)}` ... `X_J = X_{J₀} ⊔ Z_ρ`".

`exists_section_diagram_rho` restores the common betas on the selected residue `ρ`: if the core
of `E` has the residue quotient `J₀` of span `R` at phase `ρ`, and `E` has span `R q + u` with
`0 < ρ < u < q`, then `E` itself has a residue quotient `J` of span `R` at the same phase.  Applied
to the core charts of `prop:class-quotient` at a positive coincident mark (`posQuot`), this is
`PositivePhaseData` for an ordinary-(a) fine mark (`positivePhaseData_of_caseA`).

Sorry-free.

**Differs from the paper's route.**  The recursion carries the residue quotient of the source lists
(`PosQuot`), not the literal composition `E₀ = J₀ ∘_{η₀} U₀`.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- **Restoring the common betas on the selected residue.** -/
theorem exists_section_diagram_rho {q R u : ℕ} {ρ : ℤ} {J₀ E : Diagram} (hq : 0 < q)
    (hJ₀ : IsConnectedSkew J₀) (hsJ₀ : span J₀ = R) (hE : IsConnectedSkew E)
    (hsE : (span E : ℤ) = R * q + u) (hρ0 : 0 < ρ) (hρu : ρ < u) (huq : u < q)
    (h : ResidueQuotient (coreDiagram E) q ρ J₀) :
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = R ∧ ResidueQuotient E q ρ J := by
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqp : (0 : ℤ) < q := by exact_mod_cast hq
  have huq' : (u : ℤ) < q := by exact_mod_cast huq
  have hX := betaX_coreDiagram hE
  have hY := betaY_coreDiagram hE
  set Z : Finset ℤ := ((betaX E ∩ betaY E).filter fun z => (q : ℤ) ∣ z - ρ).image
    fun z => (z - ρ) / q with hZ
  have hR0 : (0 : ℤ) ∈ betaY J₀ := (betaY_iff_word hJ₀ 0).2 (Or.inl rfl)
  have hRX : (R : ℤ) ∈ betaX J₀ := by
    rw [betaX_iff_word hJ₀]; left; rw [hsJ₀]
  have hρY : ρ ∈ betaY E \ betaX E := by
    have := ((h.2 ρ).2 ⟨0, hR0, by ring⟩).1
    rwa [hY] at this
  have hRqX : (R : ℤ) * q + ρ ∈ betaX E \ betaY E := by
    have := ((h.1 ((q : ℤ) * R + ρ)).2 ⟨R, hRX, rfl⟩).1
    rw [hX] at this
    rwa [show (R : ℤ) * q + ρ = q * R + ρ by ring]
  have hmemZ : ∀ z ∈ Z, ∃ w ∈ betaX E ∩ betaY E, (q : ℤ) ∣ w - ρ ∧ z = (w - ρ) / q := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hw, hd⟩ := Finset.mem_filter.1 hw
    exact ⟨w, hw, hd, rfl⟩
  have hZrange : ∀ z ∈ Z, 1 ≤ z ∧ z < R := by
    intro z hz
    obtain ⟨w, hw, ⟨c, hc⟩, rfl⟩ := hmemZ z hz
    obtain ⟨hwX, hwY⟩ := Finset.mem_inter.1 hw
    have hk : (w - ρ) / q = c := by rw [hc]; exact Int.mul_ediv_cancel_left _ hq0
    rw [hk]
    have h1 := (betaX_bounds hE hwX).1
    have h2 := (betaX_bounds hE hwX).2
    have h3 := (betaY_bounds hE hwY).2
    have hwc : w = q * c + ρ := by linarith
    refine ⟨?_, ?_⟩
    · by_contra hc1
      have hc0 : c ≤ 0 := by omega
      rcases hc0.lt_or_eq with hlt | heq
      · nlinarith
      · rw [heq] at hwc
        have : w = ρ := by linarith
        rw [this] at hwX
        exact (Finset.mem_sdiff.1 hρY).2 hwX
    · by_contra hc1
      have hc0 : (R : ℤ) ≤ c := by omega
      rcases hc0.lt_or_eq with hlt | heq
      · have : (R + 1 : ℤ) ≤ c := by omega
        nlinarith
      · rw [← heq] at hwc
        have : w = R * q + ρ := by linarith
        rw [this] at hwY
        exact (Finset.mem_sdiff.1 hRqX).2 hwY
  have hZX : Disjoint (betaX J₀) Z := by
    rw [Finset.disjoint_left]
    intro x' hx' hz
    obtain ⟨w, hw, ⟨c, hc⟩, hzc⟩ := hmemZ x' hz
    have hk : (w - ρ) / q = c := by rw [hc]; exact Int.mul_ediv_cancel_left _ hq0
    rw [hk] at hzc
    subst hzc
    have := ((h.1 w).2 ⟨x', hx', by linarith⟩).1
    rw [hX] at this
    exact (Finset.mem_sdiff.1 this).2 (Finset.mem_inter.1 hw).2
  have hZY : Disjoint (betaY J₀) Z := by
    rw [Finset.disjoint_left]
    intro y' hy' hz
    obtain ⟨w, hw, ⟨c, hc⟩, hzc⟩ := hmemZ y' hz
    have hk : (w - ρ) / q = c := by rw [hc]; exact Int.mul_ediv_cancel_left _ hq0
    rw [hk] at hzc
    subst hzc
    have := ((h.2 w).2 ⟨y', hy', by linarith⟩).1
    rw [hY] at this
    exact (Finset.mem_sdiff.1 this).2 (Finset.mem_inter.1 hw).1
  obtain ⟨J, hJ, hsJ, hJX, hJY⟩ := exists_connected_of_lists hJ₀ hsJ₀ hZrange hZX hZY
  have hmem : ∀ {w : ℤ} {c : ℤ}, w - ρ = q * c → (w - ρ) / q = c := fun {w c} hc => by
    rw [hc]; exact Int.mul_ediv_cancel_left _ hq0
  refine ⟨J, hJ, hsJ, fun x => ?_, fun y => ?_⟩
  · constructor
    · rintro ⟨hx, c, hc⟩
      refine ⟨c, ?_, by linarith⟩
      rw [hJX, Finset.mem_union]
      by_cases hxY : x ∈ betaY E
      · right
        exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hx, hxY⟩,
          ⟨c, hc⟩⟩, hmem hc⟩
      · left
        obtain ⟨x', hx', hxe⟩ := (h.1 x).1 ⟨by rw [hX]; exact Finset.mem_sdiff.2 ⟨hx, hxY⟩,
          ⟨c, hc⟩⟩
        have : x' = c := mul_left_cancel₀ hq0 (by linarith)
        exact this ▸ hx'
    · rintro ⟨x', hx', rfl⟩
      rw [hJX, Finset.mem_union] at hx'
      refine ⟨?_, x', by ring⟩
      rcases hx' with hx' | hz
      · have := ((h.1 (q * x' + ρ)).2 ⟨x', hx', rfl⟩).1
        rw [hX] at this
        exact (Finset.mem_sdiff.1 this).1
      · obtain ⟨w, hw, ⟨c, hc⟩, hzc⟩ := hmemZ x' hz
        rw [hmem hc] at hzc
        subst hzc
        rw [show (q : ℤ) * x' + ρ = w by linarith]
        exact (Finset.mem_inter.1 hw).1
  · constructor
    · rintro ⟨hy, c, hc⟩
      refine ⟨c, ?_, by linarith⟩
      rw [hJY, Finset.mem_union]
      by_cases hyX : y ∈ betaX E
      · right
        exact Finset.mem_image.2 ⟨y, Finset.mem_filter.2 ⟨Finset.mem_inter.2 ⟨hyX, hy⟩,
          ⟨c, hc⟩⟩, hmem hc⟩
      · left
        obtain ⟨y', hy', hye⟩ := (h.2 y).1 ⟨by rw [hY]; exact Finset.mem_sdiff.2 ⟨hy, hyX⟩,
          ⟨c, hc⟩⟩
        have : y' = c := mul_left_cancel₀ hq0 (by linarith)
        exact this ▸ hy'
    · rintro ⟨y', hy', rfl⟩
      rw [hJY, Finset.mem_union] at hy'
      refine ⟨?_, y', by ring⟩
      rcases hy' with hy' | hz
      · have := ((h.2 (q * y' + ρ)).2 ⟨y', hy', rfl⟩).1
        rw [hY] at this
        exact (Finset.mem_sdiff.1 this).1
      · obtain ⟨w, hw, ⟨c, hc⟩, hzc⟩ := hmemZ y' hz
        rw [hmem hc] at hzc
        subst hzc
        rw [show (q : ℤ) * y' + ρ = w by linarith]
        exact (Finset.mem_inter.1 hw).2

/-- **The offset data of an ordinary-(a) positive coincident mark.**  The core charts of the two
parents satisfy the hypotheses of `prop:class-quotient` with a coincident core mark of the same
period, width and phases (`core_chart_coin_phases`); `posQuot` gives the residue quotient of the
core of `E`, and `exists_section_diagram_rho` restores the common betas. -/
theorem positivePhaseData_core (hP : PhaseClosure) {n : ℕ} {F H : Diagram} {χ χ' : Chart}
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
  obtain ⟨ρ, J₀, hJ₀, hsJ₀, -, hr, hq⟩ := posQuot hP hJB hQ s hcoin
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

end SkewRibbonPeriod
