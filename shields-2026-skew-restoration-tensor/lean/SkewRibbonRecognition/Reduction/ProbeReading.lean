-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/ProbeReading.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/ProbeReading.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/ProbeReading.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.WeightTwo
import SkewMarkedFactor.Covariance
import SkewMarkedFactor.MixedCovariance

/-!
# Reading the domino probe from the parent

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`, `rt:domino-readout`): for an ordinary legal mark `η` and a ribbon outer `D`
of `k + 2` cells,
\[
 \mathcal N\, V_{kp}\, s_{D\circ_\eta E} = \xi^k\,(\gamma\,\Phi(p_2) + \lambda\, s_E^2),
 \qquad \gamma \ne 0,
\]
with `Φ` the read-outer composition map, `ξ = δ_p s_E` and `𝒩` the full normalizer.  Dividing by
the scalar `S = ξ^{k+2}/𝒩` of the paper gives `ξ² V_{kp} P / S = γ Φ(p₂) + λ e²`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

theorem pPoly_one : pPoly 1 = hPos 1 := by
  rw [pPoly]; simp

theorem readoutMap_pPoly_one (η : MarkedInner) : readoutMap η (pPoly 1) = cellSchur η.E := by
  rw [pPoly_one, readoutMap]
  split_ifs
  · rw [AlgHom.comp_apply, schurInvolution_hPos, elem_one, ← hPos_one, compositionMap_h_one]
  · exact compositionMap_h_one η

/-- The read outer of a ribbon is again a ribbon of the same area. -/
theorem readoutOuter_ribbon (η : MarkedInner) {D : Diagram} (hD : IsRibbon D) :
    ∃ D' : Diagram, IsRibbon D' ∧ D'.card = D.card ∧ readoutOuter η D = cellSchur D' := by
  unfold readoutOuter
  split_ifs
  · exact ⟨antitranspose D, is_ribbon_antitranspose hD, card_antitranspose D,
      (cellSchur_antitranspose D).symm⟩
  · exact ⟨D, hD, rfl, rfl⟩

/-- **`rt:domino-readout`, ordinary case, for a given weight-two expansion** `W = γ p₂ + b p₁²`
of `(p V_k + θ δ_k)` applied to the read outer. -/
theorem ordinary_probe_identity {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary)
    {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ} (hk : 0 < k) {γ b : ℚ}
    (hW : mixedOp (η.period : ℚ) ((readoutOffset η : ℤ) : ℚ) k (readoutOuter η D) =
      C γ * pPoly 2 + C b * pPoly 1 ^ 2) :
    fullNormalizer η D * wDeriv (k * η.period.toNat) (cellSchur (η.compose D)) =
      xi η ^ k * (C γ * readoutMap η (pPoly 2) + C b * cellSchur η.E ^ 2) := by
  have hcov := readout_weighted_covariance hη ho hk (readoutOuter η D)
  rw [readoutMap_outer hη hD, hW] at hcov
  rw [Derivation.leibniz, vKilled_fullNormalizer hη D k hk] at hcov
  simp only [smul_eq_mul, mul_zero, add_zero] at hcov
  have hCm : ∀ a : ℚ, readoutMap η (C a) = C a := fun a => MvPolynomial.algHom_C _ a
  rw [map_add, map_mul, map_mul, map_pow, hCm, hCm, readoutMap_pPoly_one] at hcov
  exact hcov

/-- **`rt:domino-readout`, ordinary case.** -/
theorem ordinary_probe_reading {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary)
    {D : Diagram} (hD : IsRibbon D) {k : ℕ} (hk : 0 < k) (hc : D.card = k + 2) :
    ∃ γ b : ℚ, γ ≠ 0 ∧
      fullNormalizer η D * wDeriv (k * η.period.toNat) (cellSchur (η.compose D)) =
        xi η ^ k * (C γ * readoutMap η (pPoly 2) + C b * cellSchur η.E ^ 2) := by
  obtain ⟨D', hD', hc', hQ⟩ := readoutOuter_ribbon η hD
  have hper := hη.period_pos
  have hpq : (0 : ℚ) < (η.period : ℚ) := by exact_mod_cast hper
  obtain ⟨-, -, -, hlt1, hlt2⟩ := ordinary_covariance hη ho
  have hρ : |((readoutOffset η : ℤ) : ℚ)| < (η.period : ℚ) := by
    rw [abs_lt]; constructor <;> [have := hlt1; have := hlt2] <;> exact_mod_cast ‹_›
  obtain ⟨γ, b, hγ, hmix⟩ := mixedOp_ribbon_domino (η.period : ℚ) _ hpq hρ hk hD' (by omega)
  exact ⟨γ, b, hγ, ordinary_probe_identity hη ho hD.1 hk (by rw [hQ]; exact hmix)⟩

theorem compositionMap_pPoly_one (η : MarkedInner) :
    compositionMap η (pPoly 1) = cellSchur η.E := by
  rw [pPoly_one]; exact compositionMap_h_one η

/-- **`rt:domino-readout`, mixed case.** -/
theorem mixed_probe_reading {η : MarkedInner} (hη : η.IsLegal) (hm : η.case.IsMixed)
    {D : Diagram} (hD : IsRibbon D) {k : ℕ} (hk : 0 < k) (hc : D.card = k + 2) :
    ∃ γ b : ℚ, γ ≠ 0 ∧
      fullNormalizer η D * wDeriv (k * η.period.toNat) (cellSchur (η.compose D)) =
        mixedChi η ^ k * (C γ * compositionMap η (pPoly 2) + C b * cellSchur η.E ^ 2) := by
  obtain ⟨s, t, hph, hlt⟩ := mixed_rho_exists hη hm
  have hn := dForm_legalNonempty hη hm
  have hwp := hn.width_lt_period
  rw [dForm_period] at hwp
  have hph' := hph
  obtain ⟨h1, h2, h3, h4, -⟩ := hph
  have hpq : (0 : ℚ) < (η.period : ℚ) := by
    have := hη.period_pos; exact_mod_cast this
  have hρ : |((s - t : ℤ) : ℚ)| < (η.period : ℚ) := by
    have a1 : (0 : ℤ) < s - t := by omega
    have a2 : s - t < η.period := by omega
    rw [abs_lt]
    have a3 : (0 : ℚ) < ((s - t : ℤ) : ℚ) := by exact_mod_cast a1
    exact ⟨by linarith, by exact_mod_cast a2⟩
  obtain ⟨γ, b, hγ, hmix⟩ := mixedOp_ribbon_domino (η.period : ℚ) _ hpq hρ hk hD (by omega)
  refine ⟨γ, b, hγ, ?_⟩
  have hcov := (mixed_covariance_full hη hm hph').2.1 k hk (cellSchur D)
  rw [compositionMap_cellSchur hη hD.1, Derivation.leibniz, vKilled_fullNormalizer hη D k hk] at hcov
  simp only [smul_eq_mul, mul_zero, add_zero] at hcov
  rw [hmix, map_add, map_mul, map_mul, map_pow] at hcov
  have hCm : ∀ a : ℚ, compositionMap η (C a) = C a := fun a => MvPolynomial.algHom_C _ a
  rw [hCm, hCm, compositionMap_pPoly_one] at hcov
  exact hcov

end SkewRibbonRecognition
