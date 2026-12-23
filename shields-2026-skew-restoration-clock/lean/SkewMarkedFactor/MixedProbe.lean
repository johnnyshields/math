-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/MixedProbe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/MixedProbe.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.Covariance

/-!
# Mixed probes and maximal coarse weight

«Discrete interiors at a common period» (`sec:discrete`, `prop:mixed-discrete`) of
`shields-2026-skew-marked-factor.tex`.
-/

noncomputable section
namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial

variable {η θ : MarkedInner} {D D' : Diagram}

/-- The positive mixed phase is less than the period. -/
theorem mixed_phase_bounds (h : η.IsLegal) (hm : η.case.IsMixed) {s t : ℤ}
    (hph : η.dForm.IsPhases s t) : 0 < s - t ∧ s - t < η.period := by
  have hn := dForm_legalNonempty h hm
  have hd := dForm_case_d hm
  have hlt := hn.phases_lt (Or.inr hd) hph
  have hp := hn.width_lt_period
  obtain ⟨hs₁, hs₂, ht₁, ht₂, -, -⟩ := hph
  simp only [dForm_period] at hp
  omega

/-- Weighted covariance on an actual mixed composition, in either mixed convention. -/
theorem mixed_parent_word (h : η.IsLegal) (hm : η.case.IsMixed) {s t : ℤ}
    (hph : η.dForm.IsPhases s t) (hD : IsConnectedSkew D) (ν : List ℕ)
    (hν : ∀ k ∈ ν, 0 < k) :
    fullNormalizer η D * wWord η.period.toNat ν (cellSchur (η.compose D)) =
      mixedChi η ^ ν.sum * compositionMap η
        (mixedWord (η.period : ℚ) ((s - t : ℤ) : ℚ) ν (cellSchur D)) := by
  simpa only [one_mul] using wWord_cov η.period.toNat _ _ (compositionMap η) (mixedChi η)
    (fullNormalizer η D) (vKilled_mixedChi h) (vKilled_fullNormalizer h D)
    (mixed_covariance_full h hm hph).2.1 ν hν (cellSchur D) (cellSchur (η.compose D)) 1
    (VKilled.one _) (by rw [one_mul, compositionMap_cellSchur h hD])

/-- The coarse weight is the largest total index of an active weighted word of the parent. -/
theorem mixed_parent_word_weight (h : η.IsLegal) (hm : η.case.IsMixed) {s t : ℤ}
    (hph : η.dForm.IsPhases s t) (hD : IsConnectedSkew D) :
    (∀ ν : List ℕ, (∀ k ∈ ν, 0 < k) → D.card < ν.sum →
      wWord η.period.toNat ν (cellSchur (η.compose D)) = 0) ∧
    ∃ ν : List ℕ, (∀ k ∈ ν, 0 < k) ∧ ν.sum = D.card ∧
      wWord η.period.toNat ν (cellSchur (η.compose D)) ≠ 0 := by
  have hh := isWeightedHomogeneous_cellSchur hD.1
  constructor
  · intro ν hν hlt
    have hz := (mixedWord_homogeneous (η.period : ℚ) ((s - t : ℤ) : ℚ) ν hν hh).2 hlt
    have e := mixed_parent_word h hm hph hD ν hν
    rw [hz, map_zero, mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left (fullNormalizer_ne_zero h D)
  · have hρ : (0 : ℚ) < ((s - t : ℤ) : ℚ) := by
      exact_mod_cast (mixed_phase_bounds h hm hph).1
    by_contra hn
    apply cellSchur_ne_zero_of_connected hD
    refine readout_injective (η.period : ℚ) ((s - t : ℤ) : ℚ) hρ hh ?_
    intro ν hν hsum _
    have hzero : wWord η.period.toNat ν (cellSchur (η.compose D)) = 0 := by
      by_contra hz
      exact hn ⟨ν, hν, hsum, hz⟩
    have hhom := (mixedWord_homogeneous (η.period : ℚ) ((s - t : ℤ) : ℚ) ν hν hh).1
    rw [hsum, Nat.sub_self] at hhom
    have hc := homogeneous_zero_eq_C hhom
    have e := mixed_parent_word h hm hph hD ν hν
    rw [hzero, mul_zero, hc, Phi_const, zero_eq_mul] at e
    have hc0 := e.resolve_left (pow_ne_zero _ (mixedChi_ne_zero h))
    rw [hc, hc0]

/-- Equal mixed parents at a common period have the same outer area, with no shape condition on
 either outer. -/
theorem mixed_outer_card_eq (h : η.IsLegal) (h' : θ.IsLegal)
    (hm : η.case.IsMixed) (hm' : θ.case.IsMixed) (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (hp : η.period = θ.period)
    (hP : cellSchur (η.compose D) = cellSchur (θ.compose D')) : D.card = D'.card := by
  obtain ⟨s, t, hph, -⟩ := mixed_rho_exists h hm
  obtain ⟨s', t', hph', -⟩ := mixed_rho_exists h' hm'
  obtain ⟨h1, ν, hν, hn, hne⟩ := mixed_parent_word_weight h hm hph hD
  obtain ⟨h2, ν', hν', hn', hne'⟩ := mixed_parent_word_weight h' hm' hph' hD'
  have hp' := congrArg Int.toNat hp
  rw [← hp', ← hP] at h2 hne'
  apply le_antisymm
  · by_contra! hlt
    exact hne (h2 ν hν (hn.symm ▸ hlt))
  · by_contra! hlt
    exact hne' (h1 ν' hν' (hn'.symm ▸ hlt))

/-- Iterated covariance specialized to mode one. -/
theorem mixed_parent_iterate (h : η.IsLegal) (hm : η.case.IsMixed) {s t : ℤ}
    (hph : η.dForm.IsPhases s t) (hD : IsConnectedSkew D) (j : ℕ) :
    fullNormalizer η D * (wDeriv η.period.toNat)^[j] (cellSchur (η.compose D)) =
      mixedChi η ^ j * compositionMap η
        ((mixedOp (η.period : ℚ) ((s - t : ℤ) : ℚ) 1)^[j] (cellSchur D)) := by
  have e := mixed_parent_word h hm hph hD (List.replicate j 1) (fun a ha => by
    rw [List.eq_of_mem_replicate ha]; exact Nat.one_pos)
  simpa only [wWord_replicate_one, mixedWord_replicate_one, List.sum_replicate, smul_eq_mul,
    mul_one] using e

/-- Terminal data for any connected outer whose terminal specialization is nonzero. -/
theorem mixed_parent_chain (h : η.IsLegal) (hm : η.case.IsMixed) {s t : ℤ}
    (hph : η.dForm.IsPhases s t) (hD : IsConnectedSkew D)
    (hκ : powerSumSpecialize (((s - t : ℤ) : ℚ) / (η.period : ℚ)) (cellSchur D) ≠ 0) :
    ∃ κ : ℚ, κ ≠ 0 ∧
      (wDeriv η.period.toNat)^[D.card] (cellSchur (η.compose D)) ≠ 0 ∧
      (∀ j, D.card < j → (wDeriv η.period.toNat)^[j] (cellSchur (η.compose D)) = 0) ∧
      (wDeriv η.period.toNat)^[D.card - 1] (cellSchur (η.compose D)) *
          wDeriv η.period.toNat (cellSchur η.E) =
        (wDeriv η.period.toNat)^[D.card] (cellSchur (η.compose D)) * cellSchur η.E ∧
      ∀ ν : List ℕ, (∀ k ∈ ν, 0 < k) → ν.sum = D.card → ∃ c : ℚ,
        mixedWord (η.period : ℚ) ((s - t : ℤ) : ℚ) ν (cellSchur D) = C c ∧
        C κ * wWord η.period.toNat ν (cellSchur (η.compose D)) =
          C c * (wDeriv η.period.toNat)^[D.card] (cellSchur (η.compose D)) := by
  have hp : (0 : ℚ) < (η.period : ℚ) := by exact_mod_cast h.period_pos
  have hρ : (0 : ℚ) < ((s - t : ℤ) : ℚ) := by
    exact_mod_cast (mixed_phase_bounds h hm hph).1
  obtain ⟨κ, hk, -, hV, hVz, hrat, hν⟩ := weighted_chain η.period.toNat _ _ hp.ne' hρ.ne'
    (compositionMap η) (mixedChi η) (fullNormalizer η D) (vKilled_mixedChi h)
    (vKilled_fullNormalizer h D) (fullNormalizer_ne_zero h D) (mixedChi_ne_zero h)
    (mixed_covariance_full h hm hph).2.1 (cellSchur (η.compose D)) (cellSchur D)
    hD.2.1.card_pos (isWeightedHomogeneous_cellSchur hD.1) hκ
    (compositionMap_cellSchur h hD).symm
  rw [compositionMap_h_one] at hrat
  rw [(mixed_covariance_full h hm hph).2.2]
  exact ⟨κ, hk, hV, hVz, hrat, hν⟩

private theorem mixed_inner_readout_of_active (h : η.IsLegal) (hm : η.case.IsMixed) {s t : ℤ}
    (hph : η.dForm.IsPhases s t) {D : Diagram}
    (hD : IsConnectedSkew D)
    (hV : (wDeriv η.period.toNat)^[D.card] (cellSchur (η.compose D)) ≠ 0)
    (hrat : (wDeriv η.period.toNat)^[D.card - 1] (cellSchur (η.compose D)) *
        wDeriv η.period.toNat (cellSchur η.E) =
      (wDeriv η.period.toNat)^[D.card] (cellSchur (η.compose D)) * cellSchur η.E) :
    primitive (reducedNumerator
      ((wDeriv η.period.toNat)^[D.card - 1] (cellSchur (η.compose D)))
      ((wDeriv η.period.toNat)^[D.card] (cellSchur (η.compose D)))) = cellSchur η.E := by
  have hn := dForm_legalNonempty h hm
  have hd := dForm_case_d hm
  have hcop := mixed_inner_coprime hn hd hph (hn.phases_lt (Or.inr hd) hph)
  rw [dForm_period, dForm_E_schur] at hcop
  exact primitive_reducedNumerator_of_ratio h.1.1.1
    (wIterate_penultimate_ne_zero hD.2.1.card_pos hV) hcop hrat

/-- One active mixed parent determines the two factor functions, positive phase and local
multiplier even when the other connected outer has no prescribed interior. -/
theorem mixed_factor_eq_of_nonzero_specialization (h : η.IsLegal) (h' : θ.IsLegal)
    (hm : η.case.IsMixed) (hm' : θ.case.IsMixed) (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') {s t s' t' : ℤ}
    (hph : η.dForm.IsPhases s t) (hph' : θ.dForm.IsPhases s' t')
    (hκ : powerSumSpecialize (((s - t : ℤ) : ℚ) / (η.period : ℚ)) (cellSchur D) ≠ 0)
    (hp : η.period = θ.period)
    (hP : cellSchur (η.compose D) = cellSchur (θ.compose D')) :
    D.card = D'.card ∧ cellSchur η.E = cellSchur θ.E ∧ cellSchur D = cellSchur D' ∧
      s - t = s' - t' ∧ mixedChi η = mixedChi θ := by
  have hcard := mixed_outer_card_eq h h' hm hm' hD hD' hp hP
  have hpt := congrArg Int.toNat hp
  obtain ⟨κ, hk, hV, -, hrat, hν⟩ := mixed_parent_chain h hm hph hD hκ
  have hV' : (wDeriv θ.period.toNat)^[D'.card] (cellSchur (θ.compose D')) ≠ 0 := by
    rw [← hpt, ← hcard, ← hP]
    exact hV
  have hκ' : powerSumSpecialize (((s' - t' : ℤ) : ℚ) / (θ.period : ℚ)) (cellSchur D') ≠ 0 := by
    intro hz
    have hp' : (θ.period : ℚ) ≠ 0 := by exact_mod_cast h'.period_pos.ne'
    have e := mixed_parent_iterate h' hm' hph' hD' D'.card
    rw [mixedOp_iterate_terminal hp' (isWeightedHomogeneous_cellSchur hD'.1), hz,
      mul_zero, map_zero, map_zero, mul_zero] at e
    exact mul_ne_zero (fullNormalizer_ne_zero h' D') hV' e
  obtain ⟨κ', hk', -, -, hrat', hν'⟩ := mixed_parent_chain h' hm' hph' hD' hκ'
  have hE := mixed_inner_readout_of_active h hm hph hD hV hrat
  have hE' := mixed_inner_readout_of_active h' hm' hph' hD' hV' hrat'
  rw [← hpt, ← hcard, ← hP] at hE'
  have hsE := hE.symm.trans hE'
  have hn := dForm_legalNonempty h hm
  have hn' := dForm_legalNonempty h' hm'
  have hd := dForm_case_d hm
  have hd' := dForm_case_d hm'
  have hρ := phase_unique hn hn' hd hd' hph hph'
    (hn.phases_lt (Or.inr hd) hph) (hn'.phases_lt (Or.inr hd') hph')
    (by simpa only [dForm_period] using hp) (by simpa only [dForm_E_schur] using hsE)
  have hrhopos : (0 : ℚ) < ((s - t : ℤ) : ℚ) := by
    exact_mod_cast (mixed_phase_bounds h hm hph).1
  have hChi : mixedChi η = mixedChi θ := by
    have e := (mixed_covariance_full h hm hph).2.2.symm.trans
      (show wDeriv η.period.toNat (cellSchur η.E) = _ by
        rw [hpt, hsE, (mixed_covariance_full h' hm' hph').2.2, ← hρ])
    exact mul_left_cancel₀ (C_ne_zero.mpr hrhopos.ne') e
  rw [← hp, ← hP, ← hcard, ← hρ] at hν'
  have hprop := outer_proportional η.period.toNat (η.period : ℚ) ((s - t : ℤ) : ℚ)
    hrhopos hV (isWeightedHomogeneous_cellSchur hD.1)
    (by rw [hcard]; exact isWeightedHomogeneous_cellSchur hD'.1) hν hν'
  exact ⟨hcard, hsE, eq_of_scaled_cellSchur hD.1 hD'.1 hk' hk hprop, hρ, hChi⟩

/-- The canonical weighted probe, evaluated in the actual fraction field. -/
def mixedProbeValue (p a : ℕ) (P E χ : Lambda) (τ α β : ℚ) : ReadoutField :=
  (algebraMap Lambda ReadoutField (C α))⁻¹ *
    (actualRatio (χ ^ 2 * C τ * (wDeriv p)^[a - 2] P) ((wDeriv p)^[a] P) -
      algebraMap Lambda ReadoutField (C β * E ^ 2))

set_option maxHeartbeats 600000 in
-- The covariance display expands coercions out of both the polynomial and its fraction field.
/-- When the terminal and weight-two data are active, the weighted probe is exactly the
normalized Schur function of the row-two composition. -/
theorem mixed_probe_display (h : η.IsLegal) (hm : η.case.IsMixed) {s t : ℤ}
    (hph : η.dForm.IsPhases s t) (hD : IsConnectedSkew D) (ha : 2 ≤ D.card)
    {τ α β : ℚ} (hτ : τ ≠ 0) (hα : α ≠ 0)
    (htop : (mixedOp (η.period : ℚ) ((s - t : ℤ) : ℚ) 1)^[D.card] (cellSchur D) = C τ)
    (htwo : (mixedOp (η.period : ℚ) ((s - t : ℤ) : ℚ) 1)^[D.card - 2] (cellSchur D) =
      C α * hPos 2 + C β * hPos 1 ^ 2) :
    mixedProbeValue η.period.toNat D.card (cellSchur (η.compose D)) (cellSchur η.E)
      (mixedChi η) τ α β =
      algebraMap Lambda ReadoutField (normalizerRow η * cellSchur (η.compose (rowCells 0 2))) := by
  let P := cellSchur (η.compose D)
  let T := (wDeriv η.period.toNat)^[D.card] P
  let U := (wDeriv η.period.toNat)^[D.card - 2] P
  let f := normalizerRow η * cellSchur (η.compose (rowCells 0 2))
  have hT := mixed_parent_iterate h hm hph hD D.card
  rw [htop, Phi_const] at hT
  change fullNormalizer η D * T = mixedChi η ^ D.card * C τ at hT
  have hT0 : T ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hT
    exact mul_ne_zero (pow_ne_zero _ (mixedChi_ne_zero h)) (C_ne_zero.mpr hτ) hT.symm
  have hU := mixed_parent_iterate h hm hph hD (D.card - 2)
  rw [htwo, map_add, compositionMap_C_mul, compositionMap_C_mul, map_pow,
    compositionMap_h_one, compositionMap_hPos η (by decide : 1 ≤ 2)] at hU
  simp only [show (2 : ℕ) - 1 = 1 by decide, pow_one] at hU
  change fullNormalizer η D * U =
    mixedChi η ^ (D.card - 2) * (C α * f + C β * cellSchur η.E ^ 2) at hU
  have hcross : mixedChi η ^ 2 * C τ * U = T * (C α * f + C β * cellSchur η.E ^ 2) := by
    apply mul_left_cancel₀ (fullNormalizer_ne_zero h D)
    calc
      _ = mixedChi η ^ 2 * C τ * (fullNormalizer η D * U) := by ring
      _ = (mixedChi η ^ (2 + (D.card - 2)) * C τ) *
          (C α * f + C β * cellSchur η.E ^ 2) := by rw [hU, pow_add]; ring
      _ = _ := by
        rw [show 2 + (D.card - 2) = D.card by omega, ← hT]
        ring
  have hratio := actualRatio_eq_of_cross hT0 (one_ne_zero : (1 : Lambda) ≠ 0)
    (by rwa [mul_one] :
      mixedChi η ^ 2 * C τ * U * 1 = T * (C α * f + C β * cellSchur η.E ^ 2))
  change (algebraMap Lambda ReadoutField (C α))⁻¹ *
    (actualRatio (mixedChi η ^ 2 * C τ * U) T -
      algebraMap Lambda ReadoutField (C β * cellSchur η.E ^ 2)) = _
  have hc : algebraMap Lambda ReadoutField (C α) ≠ 0 := fun hz =>
    C_ne_zero.mpr hα ((IsFractionRing.injective Lambda ReadoutField) (by simpa using hz))
  rw [hratio]
  simp only [actualRatio, map_one, div_one, map_add, add_sub_cancel_right, map_mul,
    ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  exact map_mul _ _ _

/-- The same active mixed data give the same normalized row-two probe on any connected mixed
mate at the supplied period. -/
theorem mixed_probe_eq_of_nonzero_specialization (h : η.IsLegal) (h' : θ.IsLegal)
    (hm : η.case.IsMixed) (hm' : θ.case.IsMixed) (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (ha : 2 ≤ D.card) {s t s' t' : ℤ}
    (hph : η.dForm.IsPhases s t) (hph' : θ.dForm.IsPhases s' t')
    (hκ : powerSumSpecialize (((s - t : ℤ) : ℚ) / (η.period : ℚ)) (cellSchur D) ≠ 0)
    (hp : η.period = θ.period) (hP : cellSchur (η.compose D) = cellSchur (θ.compose D'))
    {α β : ℚ} (hα : α ≠ 0)
    (htwo : (mixedOp (η.period : ℚ) ((s - t : ℤ) : ℚ) 1)^[D.card - 2] (cellSchur D) =
      C α * hPos 2 + C β * hPos 1 ^ 2) :
    normalizerRow η * cellSchur (η.compose (rowCells 0 2)) =
      normalizerRow θ * cellSchur (θ.compose (rowCells 0 2)) := by
  obtain ⟨hcard, hE, hQ, hρ, hχ⟩ :=
    mixed_factor_eq_of_nonzero_specialization h h' hm hm' hD hD' hph hph' hκ hp hP
  have hp0 : (η.period : ℚ) ≠ 0 := by exact_mod_cast h.period_pos.ne'
  let τ : ℚ := (D.card.factorial : ℚ) * (η.period : ℚ) ^ D.card *
    powerSumSpecialize (((s - t : ℤ) : ℚ) / (η.period : ℚ)) (cellSchur D)
  have hτ : τ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (pow_ne_zero _ hp0)) hκ
  have htop : (mixedOp (η.period : ℚ) ((s - t : ℤ) : ℚ) 1)^[D.card] (cellSchur D) = C τ :=
    mixedOp_iterate_terminal hp0 (isWeightedHomogeneous_cellSchur hD.1)
  have h1 := mixed_probe_display h hm hph hD ha hτ hα htop htwo
  have h2 := mixed_probe_display h' hm' hph' hD' (hcard ▸ ha) hτ hα
    (by rwa [← hp, ← hρ, ← hcard, ← hQ]) (by rwa [← hp, ← hρ, ← hcard, ← hQ])
  rw [hp, hcard, hP, hE, hχ] at h1
  exact IsFractionRing.injective Lambda ReadoutField (h1.symm.trans h2)

end SkewMarkedFactor
