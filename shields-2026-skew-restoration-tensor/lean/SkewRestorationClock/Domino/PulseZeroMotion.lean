/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/PulseZeroMotion.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointMotion
import SkewRestorationClock.Domino.OrderedMotionLam
import SkewRestorationClock.Domino.PeriodSumAll
import SkewRestorationClock.Domino.StripMixed
import SkewRestorationClock.Domino.STestMotion

/-!
# `eq:ordered-motion` at the pulse zero

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `eq:compensated-motion`): "For a physical pulse `f = e_i / W`, use its positive
part as the derivation ... the constant part in the projection motion contributes zero by
`eq:period-motion`."

At the pulse zero `f = W⁻¹` has the constant coefficient `c = [z^0] W⁻¹ ≠ 0`, so no derivation
varies `𝓗` along `f`; the derivation `D` varies it along the positive part `f₊ = W⁻¹ - c`
(`posInv`).  The motion of a projection is the same for `f` and `f₊` (`motMat P 1 = 0` since `P 1`
is a scalar and `P` is idempotent), and the logarithmic derivative of `W` differs from the expected
one by the constant `l0 = c (P₁ 1 + P₂ 1 - 1)` (`lamZero`).

`ordered_motion_strips_zero`: the first ordered-motion identity at the pulse zero, with the extra
term `- Z M_{l0}` (`Z = redMat`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- **The positive part of `1/W`.** -/
noncomputable def posInv (W : LambdaField⟦X⟧) : LambdaField⟦X⟧ :=
  W⁻¹ - C (constantCoeff W⁻¹)

/-- `P 1` of a strip as a constant: zero on an input seat, one on an output seat. -/
noncomputable def stripOne (S : AnyStrip LambdaField p jtSeries) : LambdaField :=
  if S.isInp then 0 else 1

theorem cycApply_one_C (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries) :
    cycApply (cycProj S.L jtSeries S.û) 1 = C (stripOne S) := by
  rw [S.cycApply_one hp]
  unfold stripOne
  split_ifs <;> simp

/-- **The scalar of the pulse zero**: `c (P₁ 1 + P₂ 1 - 1)`, `c = [z^0] W⁻¹`. -/
noncomputable def lamZero (S₁ S₂ : AnyStrip LambdaField p jtSeries) : LambdaField :=
  constantCoeff (normW S₁ S₂)⁻¹ * (stripOne S₁ + stripOne S₂ - 1)

theorem posInv_eq (W : LambdaField⟦X⟧) :
    posInv W = W⁻¹ * (X : LambdaField⟦X⟧) ^ 0 + C (-constantCoeff W⁻¹) * 1 := by
  unfold posInv
  rw [map_neg, pow_zero, mul_one, mul_one]
  ring

/-- **The motion of a strip projection is the same along `f₊` and along `f`.** -/
theorem strip_motion_zero (hp : 0 < p) (S : AnyStrip LambdaField p jtSeries)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField) {W : LambdaField⟦X⟧}
    (hD : IsVariation D (3 * p) jtSeries (posInv W)) :
    ∃ E : Matrix (Fin p) (Fin p) LambdaField⟦X⟧, DvdJ 3 E ∧
      matD (serDer D) (cycProj S.L jtSeries S.û) =
        motMat (cycProj S.L jtSeries S.û) (W⁻¹ * (X : LambdaField⟦X⟧) ^ 0) + E := by
  obtain ⟨C', I, hL⟩ := S.exists_paddedInverse
  obtain ⟨E, hE, h⟩ := cycProj_matD_motionJ hp 3 D hL S.isCycSignal (S.û_const_ne hp) hD
  refine ⟨E, hE, ?_⟩
  rw [h, posInv_eq, motMat_add, motMat_C_mul,
    motMat_one (cycProj_idem hL (S.û_const_ne hp)) (by
      rw [S.cycApply_one hp]; by_cases hh : S.isInp <;> simp [hh])]
  simp

theorem hlog_zero (hp : 0 < p) (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (S₁ S₂ : AnyStrip LambdaField p jtSeries)
    (hD : IsVariation D (3 * p) jtSeries (posInv (normW S₁ S₂))) :
    ∀ n, n < 3 * p → coeff n (serD D (normW S₁ S₂)) =
      coeff n (normW S₁ S₂ * ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ 0 -
        cycApply (cycProj S₁.L jtSeries S₁.û) ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ 0) -
        cycApply (cycProj S₂.L jtSeries S₂.û) ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ 0) +
        C (lamZero S₁ S₂))) := by
  intro n hn
  rw [hlog_of_strips hp D S₁ S₂ hD n hn]
  congr 2
  rw [posInv_eq, cycApply_arg_add, cycApply_arg_add, cycApply_C_mul, cycApply_C_mul, mul_one,
    cycApply_one_C hp S₁, cycApply_one_C hp S₂]
  unfold lamZero
  simp only [map_mul, map_add, map_sub, map_one, map_neg]
  ring

/-- **`eq:ordered-motion` for the strips at the pulse zero**, for a variation `D` of the positive
part of `1/W`: the identity of `ordered_motion_strips_D` at `ℓ = 0` with the extra term
`- Z M_{l0}`. -/
theorem ordered_motion_strips_zero (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries (posInv (normW S₁ S₂))) :
    ∃ Err : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
      DvdJ 3 Err ∧
      matD (serDer D) (redMat S₁ S₂ S₃) =
        phaseMat p (cycApply (redMat S₁ S₂ S₃) (X ^ 0)) * indOp S₁ S₁ S₂ +
        phaseMat p (cycApply (indOp S₃ S₁ S₂) (X ^ 0)) * redMat S₁ S₂ S₃ +
        redMat S₁ S₂ S₃ * phaseMat p (cycApply (indOp S₂ S₁ S₂) (X ^ 0)) -
        indOp S₃ S₁ S₂ * phaseMat p (cycApply (redMat S₁ S₂ S₃) (X ^ 0)) -
        redMat S₁ S₂ S₃ * phaseMat p (X ^ 0) * indOp S₁ S₁ S₂ -
        indOp S₃ S₁ S₂ * phaseMat p (X ^ 0) * redMat S₁ S₂ S₃ -
        redMat S₁ S₂ S₃ * phaseMat p (C (lamZero S₁ S₂)) + Err := by
  have hW : constantCoeff (normW S₁ S₂) ≠ 0 := by
    have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
    unfold normW
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  set W := normW S₁ S₂ with hWdef
  obtain ⟨E₁, hE₁, hm₁⟩ := strip_motion_zero hp S₁ D hD
  obtain ⟨E₃, hE₃, hm₃⟩ := strip_motion_zero hp S₃ D hD
  obtain ⟨Err, hErr, h⟩ := ordered_motion_lam hp D hW (lamZero S₁ S₂) (e := (X : LambdaField⟦X⟧) ^ 0)
    (hlog_zero hp D S₁ S₂ hD) hE₁ hE₃ hm₁ hm₃
  refine ⟨Err, hErr, ?_⟩
  rw [redMat_eq]
  unfold indOp
  rw [← hWdef]
  exact h

/-- The scalar of the second identity: `c (P₄ 1 + P₃ 1 - 1)`. -/
noncomputable def lamZeroB (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries) : LambdaField :=
  constantCoeff (normW S₁ S₂)⁻¹ * (stripOne S₄ + stripOne S₃ - 1)

/-- **The two scalars agree** when the paired projection identity holds at degree zero. -/
theorem lamZeroB_eq (hp : 0 < p) {w : ℕ} (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hPS : ∀ k n, n ≤ 2 * p + w →
      coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0) :
    lamZeroB S₁ S₂ S₃ S₄ = lamZero S₁ S₂ := by
  have h := hPS 0 0 (Nat.zero_le _)
  rw [cycApply_sub, cycApply_sub, cycApply_add, pow_zero, cycApply_one_C hp, cycApply_one_C hp,
    cycApply_one_C hp, cycApply_one_C hp] at h
  simp only [← map_add, ← map_sub, coeff_zero_eq_constantCoeff_apply, constantCoeff_C] at h
  unfold lamZeroB lamZero
  have : stripOne S₄ + stripOne S₃ = stripOne S₁ + stripOne S₂ := by linear_combination (-1 : LambdaField) * h
  rw [show stripOne S₄ + stripOne S₃ - 1 = stripOne S₁ + stripOne S₂ - 1 by rw [this]]

/-- **The second ordered-motion identity at the pulse zero**, for a variation `D` of the positive
part of `1/W`. -/
theorem ordered_motion_strips_B_zero (hp : 0 < p) {w : ℕ} (hw : w < p)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hPS : ∀ k n, n ≤ 2 * p + w →
      coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries (posInv (normW S₁ S₂))) :
    ∃ Err : Matrix (Fin p) (Fin p) LambdaField⟦X⟧, LevelsZero ((p : ℤ) + w + 1) Err ∧
      matD (serDer D) (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) =
        phaseMat p (cycApply (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) (X ^ 0)) * indOp S₄ S₁ S₂ +
        phaseMat p (cycApply (indOp S₂ S₁ S₂) (X ^ 0)) * (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) +
        (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) * phaseMat p (cycApply (indOp S₃ S₁ S₂) (X ^ 0)) -
        indOp S₂ S₁ S₂ * phaseMat p (cycApply (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) (X ^ 0)) -
        (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) * phaseMat p (X ^ 0) * indOp S₄ S₁ S₂ -
        indOp S₂ S₁ S₂ * phaseMat p (X ^ 0) * (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) -
        (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) * phaseMat p (C (lamZeroB S₁ S₂ S₃ S₄)) + Err := by
  have hW : constantCoeff (normW S₁ S₂) ≠ 0 := by
    have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
    unfold normW
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  set W := normW S₁ S₂ with hWdef
  have hN3 : 2 * p + w + 1 ≤ 3 * p := by omega
  obtain ⟨E₄, hE₄, hm₄⟩ := strip_motion_zero hp S₄ D hD
  obtain ⟨E₂, hE₂, hm₂⟩ := strip_motion_zero hp S₂ D hD
  have h1 := hlog_of_strips hp D S₁ S₂ hD
  have hlog : ∀ n, n < 2 * p + w + 1 → coeff n (serD D W) =
      coeff n (W * (W⁻¹ * (X : LambdaField⟦X⟧) ^ 0 -
        cycApply (cycProj S₄.L jtSeries S₄.û) (W⁻¹ * (X : LambdaField⟦X⟧) ^ 0) -
        cycApply (cycProj S₃.L jtSeries S₃.û) (W⁻¹ * (X : LambdaField⟦X⟧) ^ 0) +
        C (lamZeroB S₁ S₂ S₃ S₄))) := by
    intro n hn
    rw [h1 n (by omega)]
    have hd : (X : LambdaField⟦X⟧) ^ (2 * p + w + 1) ∣
        cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
          cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (posInv W) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      exact cycDelta_coeff_zero hp hPS _ (by omega)
    obtain ⟨r, hr⟩ := hd
    have e : W * (posInv W - cycApply (cycProj S₁.L jtSeries S₁.û) (posInv W) -
        cycApply (cycProj S₂.L jtSeries S₂.û) (posInv W)) =
        W * (posInv W - cycApply (cycProj S₄.L jtSeries S₄.û) (posInv W) -
          cycApply (cycProj S₃.L jtSeries S₃.û) (posInv W)) - W * (X ^ (2 * p + w + 1) * r) := by
      rw [← hr]
      simp only [cycApply_sub, cycApply_add]
      ring
    have hz : coeff n (W * (X ^ (2 * p + w + 1) * r)) = 0 := by
      rw [show W * (X ^ (2 * p + w + 1) * r) = X ^ (2 * p + w + 1) * (W * r) by ring,
        coeff_X_pow_mul', if_neg (by omega)]
    rw [e, map_sub, hz, sub_zero]
    congr 2
    rw [posInv_eq, cycApply_arg_add, cycApply_arg_add, cycApply_C_mul, cycApply_C_mul, mul_one,
      cycApply_one_C hp S₃, cycApply_one_C hp S₄]
    unfold lamZeroB
    simp only [map_mul, map_add, map_sub, map_one, map_neg]
    ring
  obtain ⟨Err, hErr, hid⟩ := ordered_motionN_lam hp (2 * p + w + 1) hN3 D hW (lamZeroB S₁ S₂ S₃ S₄)
    (e := (X : LambdaField⟦X⟧) ^ 0) hlog hE₄ hE₂ hm₄ hm₂
  refine ⟨Err, hErr.mono (by push_cast; omega), ?_⟩
  unfold indOp
  rw [← hWdef]
  exact hid

end SkewRestorationClock.Domino
