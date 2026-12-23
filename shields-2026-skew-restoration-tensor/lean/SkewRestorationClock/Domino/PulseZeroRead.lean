/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PulseZeroRead.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.PulseZeroMotion

/-!
# The readings of `eq:ordered-motion` at the pulse zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `eq:compensated-motion`, `lem:joint-transfer`).

`ordered_reading_A_zero`, `ordered_reading_B_zero`: the readings of the two ordered-motion
identities at the pulse zero, at the entry of input `j` and output `m`, `m + h + T = j`:
`D (Z_{m-j}(j)) = Σ_s sixTerm (…) 0 j - l0 Z_{m-j}(j)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

theorem cycApply_mul_phaseC (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (a : LambdaField) (y : LambdaField⟦X⟧) :
    cycApply (M * phaseMat p (C a)) y = C a * cycApply M y := by
  rw [cycApply_mulMat, cycApply_phaseMat hp, cycApply_C_mul]

theorem coeff_cycApply_mul_phaseC (hp : 0 < p) (M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (a : LambdaField) (i m : ℕ) :
    coeff m (cycApply (M * phaseMat p (C a)) (X ^ i)) = a * sLevel M ((m : ℤ) - i) i := by
  rw [cycApply_mul_phaseC hp, coeff_C_mul, coeff_cycApply_monomial hp]

/-- **The reading of the first identity at the pulse zero.** -/
theorem ordered_reading_A_zero (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries)
    {h j m : ℕ} {T : ℤ} (hj : j < p) (hm : (m : ℤ) + h + T = j + 0) (hm3 : m < 3 * p)
    (hh : h ≤ 2 * p)
    (hZ : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (redMat S₁ S₂ S₃) v y = 0)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries (posInv (normW S₁ S₂))) :
    D (sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j) =
      (∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂) s
          ((h : ℤ) + T - s) 0 j) - lamZero S₁ S₂ * sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j := by
  obtain ⟨Err, hErr, hid⟩ := ordered_motion_strips_zero hp S₁ S₂ S₃ D hD
  have h1 := congrArg (fun M => coeff m (cycApply M (X ^ j))) hid
  rw [cycApply_add, map_add, cycApply_sub, map_sub, coeff_cycApply_dvdJ hp hErr hj hm3, add_zero,
    read_sixZ hp hp hj hm hh hZ, coeff_cycApply_mul_phaseC hp, coeff_cycApply_monomial hp,
    sLevel_matD hp] at h1
  exact h1

/-- **The reading of the second identity at the pulse zero.** -/
theorem ordered_reading_B_zero (hp : 0 < p) {w : ℕ} (hw : w < p)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hPS : ∀ k n, n ≤ 2 * p + w →
      coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0)
    {h j m : ℕ} {T : ℤ} (hj : j < p) (hm : (m : ℤ) + h + T = j + 0)
    (hmj : (m : ℤ) - j ≤ (p : ℤ) + w + 1) (hh : h ≤ 2 * p)
    (hZ : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) v y = 0)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries (posInv (normW S₁ S₂))) :
    D (sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) ((m : ℤ) - j) j) =
      (∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        sixTerm p (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) (indOp S₄ S₁ S₂) (indOp S₂ S₁ S₂)
          (indOp S₃ S₁ S₂) s ((h : ℤ) + T - s) 0 j) -
        lamZeroB S₁ S₂ S₃ S₄ * sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) ((m : ℤ) - j) j := by
  obtain ⟨Err, hErr, hid⟩ := ordered_motion_strips_B_zero hp hw S₁ S₂ S₃ S₄ hPS D hD
  have h1 := congrArg (fun M => coeff m (cycApply M (X ^ j))) hid
  rw [cycApply_add, map_add, cycApply_sub, map_sub, coeff_cycApply_monomial hp Err, hErr _ _ hmj,
    add_zero, read_sixZ hp hp hj hm hh hZ, coeff_cycApply_mul_phaseC hp, coeff_cycApply_monomial hp,
    sLevel_matD hp] at h1
  exact h1

end SkewRestorationClock.Domino
