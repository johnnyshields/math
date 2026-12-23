-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/ProbeAgree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/ProbeAgree.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/ProbeAgree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.ProbeReading

/-!
# Two charts of one parent read the same domino probe

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): "Thus both original parents read the same two probe functions."

For two proper legal ordinary charts of one parent function with the same period, the inner
function, the read outer function, the outer area, the factor `ξ`, the offset `θ` and the full
normalizer agree, and so does `Φ(p₂)`.  The outer of the first chart is a ribbon of `k + 2` cells;
only the read outer function of the second is used, through its equality with the first.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- **Both original parents read the same `Φ(p₂)`** (ordinary case). -/
theorem ordinary_probe_agree {χ ψ : Chart} (hχ : χ.IsProperLegal) (hψ : ψ.IsProperLegal)
    (hoχ : χ.ω.IsOrdinary) (hoψ : ψ.ω.IsOrdinary) (hp : χ.period = ψ.period)
    (hP : cellSchur χ.parent = cellSchur ψ.parent) {k : ℕ} (hk : 0 < k)
    (hD : IsRibbon χ.D) (hc : χ.D.card = k + 2) :
    readoutMap χ.ω (pPoly 2) = readoutMap ψ.ω (pPoly 2) := by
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
  -- the offsets agree
  have hθ : readoutOffset χ.ω = readoutOffset ψ.ω := by
    have a := (ordinary_covariance hχ.2.2.2 hoχ).2.2.1
    have b := (ordinary_covariance hψ.2.2.2 hoψ).2.2.1
    rw [← hp'', ← hE, ← hξ] at b
    have := mul_right_cancel₀ hξ0 ((a.symm.trans b) : C _ * xi χ.ω = C _ * xi χ.ω)
    exact_mod_cast MvPolynomial.C_injective _ _ this
  -- one weight-two expansion for both
  obtain ⟨D', hD', hc', hQ'⟩ := readoutOuter_ribbon χ.ω hD
  have hper := hχ.2.2.2.period_pos
  have hpq : (0 : ℚ) < (χ.ω.period : ℚ) := by exact_mod_cast hper
  obtain ⟨-, -, -, hlt1, hlt2⟩ := ordinary_covariance hχ.2.2.2 hoχ
  have hρ : |((readoutOffset χ.ω : ℤ) : ℚ)| < (χ.ω.period : ℚ) := by
    rw [abs_lt]; constructor <;> [have := hlt1; have := hlt2] <;> exact_mod_cast ‹_›
  obtain ⟨γ, b, hγ, hmix⟩ := mixedOp_ribbon_domino (χ.ω.period : ℚ) _ hpq hρ hk hD'
    (by omega)
  have hWχ : mixedOp (χ.ω.period : ℚ) ((readoutOffset χ.ω : ℤ) : ℚ) k (readoutOuter χ.ω χ.D) =
      C γ * pPoly 2 + C b * pPoly 1 ^ 2 := by rw [hQ']; exact hmix
  have hWψ : mixedOp (ψ.ω.period : ℚ) ((readoutOffset ψ.ω : ℤ) : ℚ) k (readoutOuter ψ.ω ψ.D) =
      C γ * pPoly 2 + C b * pPoly 1 ^ 2 := by
    have e : readoutOuter ψ.ω ψ.D = readoutOuter χ.ω χ.D := hQ.symm
    have hpp : (ψ.ω.period : ℚ) = (χ.ω.period : ℚ) := by
      have : χ.ω.period = ψ.ω.period := hp
      rw [this]
    rw [e, hpp, ← hθ]; exact hWχ
  have iχ := ordinary_probe_identity hχ.2.2.2 hoχ hχ.1 hk hWχ
  have iψ := ordinary_probe_identity hψ.2.2.2 hoψ hψ.1 hk hWψ
  have hk' : k * ψ.ω.period.toNat = k * χ.ω.period.toNat := by rw [← hp'']
  have hPψ : cellSchur (ψ.ω.compose ψ.D) = cellSchur (χ.ω.compose χ.D) := hP.symm
  rw [hk', ← hN, hPψ, ← hξ, ← hE] at iψ
  have hmain := iχ.symm.trans iψ
  have hξk : xi χ.ω ^ k ≠ 0 := pow_ne_zero _ hξ0
  have h1 := mul_left_cancel₀ hξk hmain
  have h2 := add_right_cancel h1
  exact mul_left_cancel₀ (MvPolynomial.C_ne_zero.mpr hγ) h2

end SkewRibbonRecognition
