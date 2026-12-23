/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/CalibrationRows.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Probes.Witness5Strips

/-!
# Calibration of two composites over the same row strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`) and
«Calibration on the pitch grid».

For two outers `A`, `B` of span `M` over the same marked inner `ω` and the same row strip `Rrow`, both with the
coframe input, the strip identities `U = γ · l(z^p)` of `ω ∘ A` and `ω ∘ B` (forward and turned, below `M p`)
have the same factor `γ`.  Then the ratios `R = U_A / U_B` and `R' = U_A^* / U_B^*` have constant term `1`,
are gridded below `M p` together with their inverses, and agree with `1` below `p`
(`calibration_of_rowStrips`).  Neither ratio is `1` in general.  This supplies the calibration inputs of the
covered pack at every pair of row-strip composites, without `lem_calibration_of_charts`.

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid PowerSeries

/-- **Calibration of two composites over the same row strip.** -/
theorem calibration_of_rowStrips {ω : MarkedInner} {p M N : ℕ} {A B Rrow : Diagram}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (hspA : span A = M) (hspB : span B = M)
    (hRrow' : IsConnectedSkew Rrow) (hspR : span Rrow = N) (hMN : M ≤ N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY Rrow i = 0) (hM : 1 ≤ M)
    (hcA : CoframeOf ω Rrow A p) (hcB : CoframeOf ω Rrow B p) :
    ∃ R R' : LambdaField⟦X⟧,
      diagU (ω.compose A) = R * diagU (ω.compose B) ∧
      unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A))) jtSeries =
        R' * unitU (Prof.span (cellProfile (ω.compose B)).2) (antiT (bdL (ω.compose B))) jtSeries ∧
      constantCoeff R = 1 ∧ constantCoeff R' = 1 ∧
      GriddedBelow p (M * p) R ∧ GriddedBelow p (M * p) R⁻¹ ∧
      GriddedBelow p (M * p) R' ∧ GriddedBelow p (M * p) R'⁻¹ ∧
      AgreeBelow p R 1 ∧ AgreeBelow p R' 1 := by
  obtain ⟨l₁, l₁', h10, h10', h1, h1'⟩ :=
    outer_strips_of_coframe hω hper hf hA hspA hRrow' hspR hMN hRrow hcA
  obtain ⟨l₂, l₂', h20, h20', h2, h2'⟩ :=
    outer_strips_of_coframe hω hper hf hB hspB hRrow' hspR hMN hRrow hcB
  have hp : 0 < p := by omega
  have hpN : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  have hCA := hω.isConnectedSkew_compose hA
  have hCB := hω.isConnectedSkew_compose hB
  have hCR := hω.isConnectedSkew_compose hRrow'
  have hγ : constantCoeff (diagU (ω.compose Rrow)) ≠ 0 := by
    rw [constantCoeff_diagU]; exact one_ne_zero
  have hγ' : constantCoeff (unitU (Prof.span (cellProfile (ω.compose Rrow)).2)
      (antiT (bdL (ω.compose Rrow))) jtSeries) ≠ 0 := by
    rw [← diagU_rotate hCR, constantCoeff_diagU]; exact one_ne_zero
  have e1 := constantCoeff_diagU (ω.compose A)
  have e2 := constantCoeff_diagU (ω.compose B)
  have e1' : constantCoeff (unitU (Prof.span (cellProfile (ω.compose A)).2)
      (antiT (bdL (ω.compose A))) jtSeries) = 1 := by
    rw [← diagU_rotate hCA, constantCoeff_diagU]
  have e2' : constantCoeff (unitU (Prof.span (cellProfile (ω.compose B)).2)
      (antiT (bdL (ω.compose B))) jtSeries) = 1 := by
    rw [← diagU_rotate hCB, constantCoeff_diagU]
  obtain ⟨g1, g2, g3, g4⟩ := ratio_gridded_of_strips hp hpN hγ h10 h20 e1 e2 h1 h2
  obtain ⟨g1', g2', g3', g4'⟩ := ratio_gridded_of_strips hp hpN hγ' h10' h20' e1' e2' h1' h2'
  refine ⟨_, _, ?_, ?_, g3, g3', g1, g2, g1', g2', g4, g4'⟩
  · rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [e2]; exact one_ne_zero), mul_one]
  · rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [e2']; exact one_ne_zero), mul_one]

end SkewRestorationClock.Probes
