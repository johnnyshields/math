-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/ProbeAgreeMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/ProbeAgreeMixed.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/ProbeAgreeMixed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.ProbeReading

/-!
# Two mixed charts of one parent read the same domino probe

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): the mixed case of "both original parents read the same two probe functions".

For two proper legal mixed charts with ribbon outers, the same period and the same parent
function, the mixed ribbon inverse gives equal inner and outer functions; the phase difference
`ρ`, the factor `χ` and the full normalizer then agree, and so does `Φ(p₂)`.  The normalizer is
read from the order `m` identity `𝒩 V_{mp} P = χ^m ρ δ_m s_D`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- The mixed readout identity for a given image `W` of the read outer. -/
theorem mixed_probe_identity {η : MarkedInner} (hη : η.IsLegal) (hm : η.case.IsMixed)
    {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ} (hk : 0 < k) {s t : ℤ}
    (hph : η.dForm.IsPhases s t) {W : Lambda}
    (hW : mixedOp (η.period : ℚ) ((s - t : ℤ) : ℚ) k (cellSchur D) = W) :
    fullNormalizer η D * wDeriv (k * η.period.toNat) (cellSchur (η.compose D)) =
      mixedChi η ^ k * compositionMap η W := by
  have hcov := (mixed_covariance_full hη hm hph).2.1 k hk (cellSchur D)
  rw [compositionMap_cellSchur hη hD, Derivation.leibniz, vKilled_fullNormalizer hη D k hk]
    at hcov
  simp only [smul_eq_mul, mul_zero, add_zero] at hcov
  rw [hW] at hcov
  exact hcov

/-- The top-order image of a ribbon outer is the nonzero constant `ρ · χ(m)`. -/
theorem mixedOp_ribbon_top (p ρ : ℚ) {D : Diagram} (hD : IsRibbon D) (hm : 0 < D.card) :
    ∃ c : ℚ, c ≠ 0 ∧
      mixedOp p ρ D.card (cellSchur D) = C (ρ * c) := by
  have hQ : IsWeightedHomogeneous degWeight (cellSchur D) D.card :=
    isWeightedHomogeneous_cellSchur hD.1.1
  have hw : wDeriv D.card (cellSchur D) = 0 := wDeriv_eq_zero_of_weight_le hQ le_rfl
  have h0 : IsWeightedHomogeneous degWeight (pDeriv D.card (cellSchur D)) 0 := by
    have := homogeneous_pDeriv hQ hm
    rwa [Nat.sub_self] at this
  have e1 : (pDeriv D.card (cellSchur D)).coeff 0 = ribbonCharacter D [D.card] := by
    have := delta_constant_eq_ribbonCharacter hD.1.1 (l := [D.card]) (by intro m hm; simp at hm; omega)
    simpa [pDerivWord] using this
  refine ⟨(pDeriv D.card (cellSchur D)).coeff 0, ?_, ?_⟩
  · rw [e1, ribbonCharacter_single hD]
    rcases neg_one_pow_eq_or ℤ (numRows D - 1) with h | h <;> simp [h]
  · rw [mixedOp_apply, hw, mul_zero, zero_add, C_mul]
    congr 1
    exact homogeneous_zero_eq_C h0

/-- **Both original parents read the same `Φ(p₂)`** (mixed case). -/
theorem mixed_probe_agree {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hmχ : χ.ω.case.IsMixed) (hmψ : ψ.ω.case.IsMixed) (hDχ : IsRibbon χ.D) (hDψ : IsRibbon ψ.D)
    (hp : χ.period = ψ.period) (hP : cellSchur χ.parent = cellSchur ψ.parent) {k : ℕ}
    (hk : 0 < k) (hc : χ.D.card = k + 2) :
    compositionMap χ.ω (pPoly 2) = compositionMap ψ.ω (pPoly 2) := by
  obtain ⟨hE, hDs⟩ := mixed_readout hχ hψ hmχ hmψ hDχ hDψ hp hP
  have hcard : ψ.D.card = χ.D.card :=
    SkewGluing.card_eq_of_cellSchur_eq hDχ.1 hDψ.1.1 hDs.symm
  have hp' : χ.ω.period.toNat = ψ.ω.period.toNat := by
    have : χ.ω.period = ψ.ω.period := hp
    rw [this]
  have hpℚ : (ψ.ω.period : ℚ) = (χ.ω.period : ℚ) := by
    have : χ.ω.period = ψ.ω.period := hp
    rw [this]
  -- phases
  obtain ⟨s, t, hph, hlt⟩ := mixed_rho_exists hχ.2.2.2 hmχ
  obtain ⟨s', t', hph', hlt'⟩ := mixed_rho_exists hψ.2.2.2 hmψ
  have hn := dForm_legalNonempty hχ.2.2.2 hmχ
  have hn' := dForm_legalNonempty hψ.2.2.2 hmψ
  have hρ : s - t = s' - t' := by
    refine phase_unique hn hn' (dForm_case_d hmχ) (dForm_case_d hmψ) hph hph' hlt hlt' ?_ ?_
    · rw [dForm_period, dForm_period]; exact hp
    · rw [dForm_E_schur, dForm_E_schur]; exact hE
  have hρ0 : (s - t : ℚ) ≠ 0 := by
    have : (0 : ℤ) < s - t := by omega
    exact_mod_cast this.ne'
  -- the factor χ
  have cχ := (mixed_covariance_full hχ.2.2.2 hmχ hph).2.2
  have cψ := (mixed_covariance_full hψ.2.2.2 hmψ hph').2.2
  rw [← hp', ← hE, ← hρ] at cψ
  have hρ0' : ((s - t : ℤ) : ℚ) ≠ 0 := by
    have : (0 : ℤ) < s - t := by omega
    exact_mod_cast this.ne'
  have hχeq : mixedChi χ.ω = mixedChi ψ.ω :=
    mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hρ0') (cχ.symm.trans cψ)
  have hPψ : cellSchur (ψ.ω.compose ψ.D) = cellSchur (χ.ω.compose χ.D) := hP.symm
  have hcompC : ∀ (η : MarkedInner) (a : ℚ), compositionMap η (C a) = C a :=
    fun η a => MvPolynomial.algHom_C _ a
  -- the full normalizers agree
  have hm : 0 < χ.D.card := by omega
  obtain ⟨c0, hc0, hWtop⟩ := mixedOp_ribbon_top (χ.ω.period : ℚ) ((s - t : ℤ) : ℚ) hDχ hm
  have iχ := mixed_probe_identity hχ.2.2.2 hmχ hDχ.1 hm hph hWtop
  have hWtopψ : mixedOp (ψ.ω.period : ℚ) ((s' - t' : ℤ) : ℚ) χ.D.card (cellSchur ψ.D) =
      C (((s - t : ℤ) : ℚ) * c0) := by
    rw [hpℚ, ← hρ, ← hDs]; exact hWtop
  have iψ := mixed_probe_identity hψ.2.2.2 hmψ hDψ.1 hm hph' hWtopψ
  rw [hcompC] at iχ iψ
  rw [← hp', hPψ, ← hχeq] at iψ
  have hRHS : mixedChi χ.ω ^ χ.D.card * C (((s - t : ℤ) : ℚ) * c0) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mixedChi_ne_zero hχ.2.2.2))
      (MvPolynomial.C_ne_zero.mpr (mul_ne_zero hρ0' hc0))
  have hX : wDeriv (χ.D.card * χ.ω.period.toNat) (cellSchur (χ.ω.compose χ.D)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at iχ
    exact hRHS iχ.symm
  have hN : fullNormalizer χ.ω χ.D = fullNormalizer ψ.ω ψ.D := by
    refine mul_right_cancel₀ hX ?_
    rw [iχ]; exact iψ.symm
  -- one weight-two expansion for both
  have hper := hχ.2.2.2.period_pos
  have hpq : (0 : ℚ) < (χ.ω.period : ℚ) := by exact_mod_cast hper
  have hρlt : |((s - t : ℤ) : ℚ)| < (χ.ω.period : ℚ) := by
    have hwp := hn.width_lt_period
    rw [dForm_period] at hwp
    obtain ⟨h1, h2, h3, h4, -⟩ := hph
    have a1 : (0 : ℤ) < s - t := by omega
    have a2 : s - t < χ.ω.period := by omega
    rw [abs_lt]
    have a3 : (0 : ℚ) < ((s - t : ℤ) : ℚ) := by exact_mod_cast a1
    exact ⟨by linarith, by exact_mod_cast a2⟩
  obtain ⟨γ, b, hγ, hmix⟩ := mixedOp_ribbon_domino (χ.ω.period : ℚ) _ hpq hρlt hk hDχ hc
  have iχ2 := mixed_probe_identity hχ.2.2.2 hmχ hDχ.1 hk hph hmix
  have hmixψ : mixedOp (ψ.ω.period : ℚ) ((s' - t' : ℤ) : ℚ) k (cellSchur ψ.D) =
      C γ * pPoly 2 + C b * pPoly 1 ^ 2 := by
    rw [hpℚ, ← hρ, ← hDs]; exact hmix
  have iψ2 := mixed_probe_identity hψ.2.2.2 hmψ hDψ.1 hk hph' hmixψ
  have hcompC' : ∀ (η : MarkedInner), compositionMap η (C γ * pPoly 2 + C b * pPoly 1 ^ 2) =
      C γ * compositionMap η (pPoly 2) + C b * cellSchur η.E ^ 2 := by
    intro η
    rw [map_add, map_mul, map_mul, map_pow, hcompC, hcompC, compositionMap_pPoly_one]
  rw [hcompC'] at iχ2 iψ2
  rw [← hp', hPψ, ← hN, ← hχeq, ← hE] at iψ2
  have hmain := iχ2.symm.trans iψ2
  have hχk : mixedChi χ.ω ^ k ≠ 0 := pow_ne_zero _ (mixedChi_ne_zero hχ.2.2.2)
  have h1 := mul_left_cancel₀ hχk hmain
  have h2 := add_right_cancel h1
  exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hγ) h2

end SkewRibbonRecognition
