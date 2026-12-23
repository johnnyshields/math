-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientAssemble.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientAssemble.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientAssemble.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientResidue
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientAnti
import SkewGluing.FoldSupplied.HypAnti

/-!
# The offset residue identities of the source lists at a positive coincident mark

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): for a positive coincident fine
mark there are a phase `τ` and a connected `J` of span `k + b` with `X_E ∩ (τ + qℤ) = q X_J + τ`
and the same for the lower list, for the actual source `E`.

A positive coincident mark is of case (a) or (b): a mixed mark has `t < s`.  Case (a) is
`positivePhaseData_core`.  Case (b) is carried to case (a) by antitransposing the whole comparison
(the chart `χ.at` keeps its outer and antitransposes its inner), which changes `E` to `AT(E)`,
and the residue quotient `J` of `AT(E)` becomes `AT(J)` for `E`
(`residueQuotient_antitranspose`).  `positiveResidueLists_of_phaseClosure` is
`PositiveResidueLists` from `PhaseClosure`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor

/-- A coincident positive fine mark has a common phase. -/
theorem coincident_of_not_distinct {η : MarkedInner} (hη : η.IsLegal) (hu : 0 < η.width)
    (hdist : ¬ DistinctPhases η) : η.IsLegalNonempty ∧ ∃ s, η.IsPhases s s := by
  have hW : η.W.Nonempty := by
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    omega
  have hl : η.IsLegalNonempty := ⟨hη, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hst : s = t := by
    by_contra hne
    exact hdist ⟨s, t, hph, hne⟩
  subst hst
  exact ⟨hl, s, hph⟩

/-- A positive coincident mark is ordinary: a mixed mark has distinct phases. -/
theorem case_of_coincident {η : MarkedInner} (hl : η.IsLegalNonempty) {s : ℤ}
    (hph : η.IsPhases s s) : η.case = .a ∨ η.case = .b := by
  cases hc : η.case
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exfalso
    have := hl.phases_lt (by simp [hc, AttachCase.IsMixed]) hph
    omega
  · exfalso
    have := hl.phases_lt (by simp [hc, AttachCase.IsMixed]) hph
    omega

/-- **Case (b), by antitransposing the whole comparison.** -/
theorem positivePhaseData_core_b (hP : PhaseClosure) {n : ℕ} {F H : Diagram} {χ χ' : Chart}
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
  obtain ⟨τ, J, hpd⟩ := positivePhaseData_core hP (F := antitranspose F) (H := antitranspose H)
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
theorem positiveResidueLists_of_phaseClosure (hP : PhaseClosure) : PositiveResidueLists := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu
  obtain ⟨hJ, -, hn, -⟩ := hset
  obtain ⟨hχ, hχ', hF, hH, hs, -, -, hk, hp, hw, hu', hbk, huq⟩ := hyp
  obtain ⟨hl, s, hph⟩ := coincident_of_not_distinct hχ'.2.2.2 (by rw [hu']; exact hu) hdist
  have key : ∃ (τ : ℕ) (J : Diagram),
      PositivePhaseData χ.ω.E χ'.period.toNat u (k + b) τ J := by
    rcases case_of_coincident hl hph with hca | hcb
    · exact positivePhaseData_core hP hJ.toJointBelow hn hχ hχ' hF hH hs hk hp hw hu' hbk huq hu
        hca ⟨s, hph⟩
    · exact positivePhaseData_core_b hP hJ.toJointBelow hn hχ hχ' hF hH hs hk hp hw hu' hbk huq
        hu hcb ⟨s, hph⟩
  obtain ⟨τ, J, h⟩ := key
  rw [← hR] at h
  exact ⟨τ, J, h⟩

end SkewRibbonPeriod
