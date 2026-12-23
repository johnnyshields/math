-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/ProbeNormalizer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/ProbeNormalizer.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/ProbeNormalizer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.ProbeAgreeMixed
import SkewRibbonRecognition.Reduction.ProbeAgree
import SkewRibbonRecognition.Reduction.ProbeMatch

/-!
# The full normalizers of two charts of one parent

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): "the recovered outer and terminal derivative determine \\(\\mathcal N_D\\)".

For two proper legal charts of one parent function with the same period, the inner functions, the
read outer functions and the full normalizers agree.  This is the content of the equal-period
readout for outers of any size, in particular of two cells.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

theorem ordinary_normalizer_eq {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hoχ : χ.ω.IsOrdinary) (hoψ : ψ.ω.IsOrdinary) (hp : χ.period = ψ.period)
    (hP : cellSchur χ.parent = cellSchur ψ.parent) :
    fullNormalizer χ.ω χ.D = fullNormalizer ψ.ω ψ.D ∧ adjustedOuter χ = adjustedOuter ψ ∧
      cellSchur χ.ω.E = cellSchur ψ.ω.E := by
  have hχo : χ.IsProperOrdinary := ⟨properReadoutLegal_of_properLegal hχ, hoχ⟩
  have hψo : ψ.IsProperOrdinary := ⟨properReadoutLegal_of_properLegal hψ, hoψ⟩
  have hp' : χ.period.toNat = ψ.period.toNat := by rw [hp]
  have hp'' : χ.ω.period.toNat = ψ.ω.period.toNat := hp'
  have rχ := factor_recovery hχo
  have rψ := factor_recovery hψo
  rw [← hP, ← hp'] at rψ
  have hcard : χ.D.card = ψ.D.card := rχ.1.symm.trans rψ.1
  have hE : cellSchur χ.ω.E = cellSchur ψ.ω.E := rχ.2.1.symm.trans rψ.2.1
  have hQ : adjustedOuter χ = adjustedOuter ψ := by
    rw [← rχ.2.2.2.1, ← rψ.2.2.2.1]
  have hξ : xi χ.ω = xi ψ.ω := by unfold xi; rw [hp'', hE]
  have hξ0 : xi χ.ω ≠ 0 := xi_ne_zero hχo.1.2.2.2 hoχ
  -- the tableau counts agree
  have hQ0 : adjustedOuter χ ≠ 0 := by
    rw [adjustedOuter_cellSchur]
    split_ifs
    · exact MarkFacts.cellSchur_ne_zero (isConnectedSkew_antitranspose hχ.1).1
    · exact MarkFacts.cellSchur_ne_zero hχ.1.1
  have ht : (standardTableauCount χ.D : ℚ) = standardTableauCount ψ.D := by
    have h := rχ.2.2.1.symm.trans rψ.2.2.1
    rw [← hQ] at h
    have := smul_left_injective ℚ hQ0 h
    exact inv_injective this
  -- the full normalizers agree
  have hN : fullNormalizer χ.ω χ.D = fullNormalizer ψ.ω ψ.D := by
    have tχ := normalized_terminal hχo
    have tψ := normalized_terminal hψo
    rw [← hP, ← hp', ← hcard] at tψ
    rw [← ht, ← hξ] at tψ
    have hX : deltaAt χ.period.toNat χ.D.card (cellSchur χ.parent) ≠ 0 :=
      ordinary_terminal_ne_zero hχo
    unfold fullNormalizer
    rw [signExponent_ordinary hoχ, signExponent_ordinary hoψ]
    simp only [pow_zero, one_mul]
    exact mul_right_cancel₀ hX (tχ.trans tψ.symm)
  exact ⟨hN, hQ, hE⟩

theorem mixed_normalizer_eq {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hmχ : χ.ω.case.IsMixed) (hmψ : ψ.ω.case.IsMixed) (hDχ : IsRibbon χ.D) (hDψ : IsRibbon ψ.D)
    (hp : χ.period = ψ.period) (hP : cellSchur χ.parent = cellSchur ψ.parent) :
    fullNormalizer χ.ω χ.D = fullNormalizer ψ.ω ψ.D := by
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
  have hm : 0 < χ.D.card := Finset.card_pos.mpr hDχ.1.2.1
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
  exact hN

end SkewRibbonRecognition
