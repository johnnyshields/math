/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/StripData.lean (cited clock)
import SkewRestorationClock.Domino.PeriodSum

/-!
# The chart-derived strip signals

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`: "The strip signals `u, v = 𝓗u`"; "put `L = E_C(E_I^t M_𝓗 E_C)^{-1}E_I^t`,
`P = M_{1/u} L M_v`").

The selected square of the neutral strip is the square of a connected skew diagram (the strip with
the neutral heads): its proper columns `C`, rows `I` and padded inverse `L` are those of
`Operators.Diagram` (`properPaddedInverse`).  The signal with the restored seat is the unique series
supported on `C ∪ {0}` with `H u` vanishing on `I` and `u(0) = a`, that is

`u = a · U`,  `U = 1 - L H`  (`isStripSignal_smul_unitU`),

for the restored coefficient `a ≠ 0`, which is arbitrary and does not occur in
`P = M_{1/u} L M_{H u}`: `P = projOp m L H` (`projOpOf_smul`).  So the chart-derived strip
projection is the ordinary projection of the neutral strip diagram, and `eq:period-motion` for it
is `Operators.partial_proj` together with `strip_log_derivative`, which carries the scalar
`∂a / a`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
  {C I : Finset (Fin (m + 1))}

/-- **The strip signal of a neutral square.**  For a padded inverse `L` of `M_H[I, C]` with
`0 ∉ C` and a nonzero seat value `a`, the series `a U`, `U = 1 - L H`, is a strip signal pair. -/
theorem isStripSignal_smul_unitU (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    {a : K} (ha : a ≠ 0) : IsStripSignal m C I H (PowerSeries.C a * unitU m L H) := by
  refine ⟨h0, ?_, ?_, ?_⟩
  · intro i hi0 hiC
    have hrow : ∀ j, L i j = 0 := hL.row_eq_zero i hiC
    have hi0' : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
    rw [coeff_C_mul]
    have : coeff (i : ℕ) (unitU m L H) = 0 := by
      simp only [unitU, map_sub, coeff_one, hi0', ite_false, zero_sub, neg_eq_zero]
      rw [coeff_ofVec_of_lt _ i.2]
      simp [Matrix.mulVec, dotProduct, hrow]
    rw [this, mul_zero]
  · rw [map_mul, constantCoeff_unitU L H (hL.row_eq_zero 0 h0)]
    simpa using ha
  · intro i hi
    have hv := coeff_valueV_of_mem hL hi
    simp only [coeffVec] at hv
    have : H * (PowerSeries.C a * unitU m L H) = PowerSeries.C a * valueV m L H := by
      unfold valueV; ring
    rw [this, coeff_C_mul, hv, mul_zero]

/-- **The restored coefficient does not occur in `P`.**  Scaling the signal by a unit constant leaves
`P = M_{1/u} L M_{H u}` unchanged. -/
theorem projOpOf_smul {a : K} (ha : a ≠ 0) (U : K⟦X⟧) :
    projOpOf L H (PowerSeries.C a * U) = projOpOf L H U := by
  unfold projOpOf
  have hinv : (PowerSeries.C a * U)⁻¹ = PowerSeries.C a⁻¹ * U⁻¹ := by
    rw [PowerSeries.mul_inv_rev, PowerSeries.C_inv, mul_comm]
  rw [hinv, mulMat_mul, mulMat_C',
    show H * (PowerSeries.C a * U) = PowerSeries.C a * (H * U) by ring, mulMat_mul, mulMat_C']
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha,
    one_smul]
end SkewRestorationClock.Domino
