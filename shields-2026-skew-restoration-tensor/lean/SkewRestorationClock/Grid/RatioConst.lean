/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/RatioConst.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.CalibrationCharts

/-!
# The two ratios of the calibration have constant term one

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`): "Set `R_σ = U_{H^σ} / U_{T_K^σ}`."

Each ratio is the quotient of two units with constant coefficient one: `ratio_p_const` for
`R_+ = U_{P₂} / U_{B}` and `ratio_m_const` for the turned ratio.  These are the hypotheses `hp0`
and `hm0` of `lem_calibration_final` and `lem_calibration_of_charts`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Strip PowerSeries

/-- `hp0`: the forward ratio has constant coefficient one. -/
theorem ratio_p_const {n : ℕ} (P : Profile n) {BT : Diagram} :
    constantCoeff (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries * (diagU BT)⁻¹) =
      1 := by
  have h1 : constantCoeff (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = 1 :=
    constantCoeff_unitU _ _
      ((Prof.isPaddedInverse_properPaddedInverse P).row_eq_zero 0
        (Prof.properPadded_zero_notMem P))
  rw [map_mul, h1, PowerSeries.constantCoeff_inv, constantCoeff_diagU]
  simp

/-- `hm0`: the turned ratio has constant coefficient one. -/
theorem ratio_m_const {n : ℕ} (P : Profile n) (BT : Diagram) :
    constantCoeff (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries *
      (unitU (Prof.span (cellProfile BT).2) (antiT (bdL BT)) jtSeries)⁻¹) = 1 := by
  have hc : ∀ {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
      {C I : Finset (Fin (m + 1))}, IsPaddedInverse (mulMat m jtSeries) L C I →
      (0 : Fin (m + 1)) ∉ C → Fin.last m ∉ I →
      constantCoeff (unitU m (antiT L) jtSeries) = 1 := by
    intro m L C I hL h0 hlast
    obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
    exact constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')
  obtain ⟨hLB, h0B, hlB⟩ := bdL_facts BT
  rw [map_mul, hc (Prof.isPaddedInverse_properPaddedInverse P) (Prof.properPadded_zero_notMem P)
    (Prof.properPadded_last_notMem P), PowerSeries.constantCoeff_inv, hc hLB h0B hlB]
  simp

end SkewRestorationClock.Grid
