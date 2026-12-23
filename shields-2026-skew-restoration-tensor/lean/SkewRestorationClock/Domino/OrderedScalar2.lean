/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedScalar2.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedScalar1

/-!
# The reading of `eq:ordered-motion` at `ℓ = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`, `eq:ordered-terms`) for the input `e_0 = 1`.

`ordered_reading_zero`: one derivation `D` and one scalar `κ` with
`D (Z_{m - j}(j)) + κ Z_{m - j}(j) = Σ_{s ≤ h} sixTerm` at `ℓ = 0`, for all `j < p`, `m < 3p`,
`m + h + T = j`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem coeff_cycApply_smulC (hp : 0 < p) (κ : LambdaField)
    (Z : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) (j m : ℕ) :
    coeff m (cycApply ((PowerSeries.C κ : LambdaField⟦X⟧) • Z) (X ^ j)) =
      κ * sLevel Z ((m : ℤ) - j) j := by
  have hC : phaseMat p (PowerSeries.C κ : LambdaField⟦X⟧) =
      (PowerSeries.C κ : LambdaField⟦X⟧) • (1 : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) := by
    have := phaseMat_C_mul (p := p) κ 1
    simpa [phaseMat_one] using this
  have e : (PowerSeries.C κ : LambdaField⟦X⟧) • Z = phaseMat p (PowerSeries.C κ) * Z := by
    rw [hC, Matrix.smul_mul, Matrix.one_mul]
  rw [e, cycApply_mulMat, cycApply_phaseMat hp, coeff_C_mul, coeff_cycApply_monomial hp]

/-- **The reading of `eq:ordered-motion` at `ℓ = 0` with one derivation for all inputs.** -/
theorem ordered_reading_zero (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries) {h T : ℕ}
    (hh : h ≤ 2 * p)
    (hZ : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (redMat S₁ S₂ S₃) v y = 0) :
    ∃ (D : SkewRestorationClock.Ribbon.DerOn LambdaField) (κ : LambdaField),
      ∀ (j m : ℕ), j < p → m + h + T = j → m < 3 * p →
      D (sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j) +
          κ * sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j =
        ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
          sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂) s
            ((h : ℤ) + T - s) ((0 : ℕ) : ℤ) j := by
  obtain ⟨D, κ, Err, hErr, hid⟩ := ordered_motion_zero hp S₁ S₂ S₃
  refine ⟨D, κ, fun j m hj hm hm3 => ?_⟩
  have h1 := congrArg (fun M => coeff m (cycApply M (X ^ j))) hid
  simp only [cycApply_add, cycApply_sub, map_add, map_sub] at h1
  unfold sixExpr at h1
  rw [coeff_cycApply_dvdJ hp hErr hj (by omega), add_zero, coeff_cycApply_smulC hp,
    coeff_cycApply_monomial hp, sLevel_matD hp] at h1
  have h2 := read_six hp (Z := redMat S₁ S₂ S₃) (C := indOp S₁ S₁ S₂) (Ct := indOp S₃ S₁ S₂)
    (Cp := indOp S₂ S₁ S₂) (h := h) (T := T) (ℓ := 0) (j := j) (m := m) hp hj (by omega) hh hZ
  rw [h2] at h1
  linear_combination h1

end SkewRestorationClock.Domino
