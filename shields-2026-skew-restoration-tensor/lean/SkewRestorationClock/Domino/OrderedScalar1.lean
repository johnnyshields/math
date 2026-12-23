/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedScalar1.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedLead3
import SkewRestorationClock.Domino.PeriodSumAll

/-!
# The motion of `Z` at `ℓ = 0`: the scalar term

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:ordered-step`): "Use `f = e_ℓ/W`, interpreting its constant part by `eq:period-motion`".

For `ℓ = 0` the series `e = 1` has a nonzero constant term, so no derivation of the letter field
has `∂𝓗 = 𝓗 e / W`.  Split `1 = e₀ + c₀ W` with `c₀ = W(0)⁻¹` and `e₀ = 1 - c₀ W`, which has a zero
constant term.

* `ordered_motion_strips_gen`: `eq:ordered-motion` for every series `e` with zero constant term.
* `sixExpr`: the right side of `eq:ordered-motion` as a function of `e`; it is `K`-linear in `e`
  (`sixExpr_sub_C_mul`).
* `sixExpr_normW`: for `e = W` it equals a scalar multiple of `Z` (the six terms with `P² = P`
  and `P 1 ∈ {0, 1}`: the cross terms `C̃ M_W C` cancel).
* `ordered_motion_zero`: a derivation `D`, a scalar `κ` and an error divisible by `t³` with
  `∂ Z = sixExpr 1 - κ Z + Err`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

/-- **`eq:ordered-motion` for an arbitrary series `e` of zero constant term.** -/
theorem ordered_motion_strips_gen (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries)
    (e : LambdaField⟦X⟧) (he : constantCoeff e = 0) :
    ∃ D : SkewRestorationClock.Ribbon.DerOn LambdaField,
      ∃ Err : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
      DvdJ 3 Err ∧
      matD (serDer D) (redMat S₁ S₂ S₃) =
        phaseMat p (cycApply (redMat S₁ S₂ S₃) e) * indOp S₁ S₁ S₂ +
        phaseMat p (cycApply (indOp S₃ S₁ S₂) e) * redMat S₁ S₂ S₃ +
        redMat S₁ S₂ S₃ * phaseMat p (cycApply (indOp S₂ S₁ S₂) e) -
        indOp S₃ S₁ S₂ * phaseMat p (cycApply (redMat S₁ S₂ S₃) e) -
        redMat S₁ S₂ S₃ * phaseMat p e * indOp S₁ S₁ S₂ -
        indOp S₃ S₁ S₂ * phaseMat p e * redMat S₁ S₂ S₃ + Err := by
  have hW : constantCoeff (normW S₁ S₂) ≠ 0 := by
    have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
    unfold normW
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  set W := normW S₁ S₂ with hWdef
  have hf0 : constantCoeff (W⁻¹ * e) = 0 := by
    rw [map_mul, he, mul_zero]
  obtain ⟨D, hD⟩ := exists_variation_series (3 * p) (W⁻¹ * e) hf0
  have hmot : ∀ S : AnyStrip LambdaField p jtSeries, ∃ E : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
      DvdJ 3 E ∧ matD (serDer D) (cycProj S.L jtSeries S.û) =
        motMat (cycProj S.L jtSeries S.û) (W⁻¹ * e) + E := by
    intro S
    obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
    obtain ⟨E, hE, h⟩ := cycProj_matD_motionJ hp 3 D hL S.isCycSignal (S.û_const_ne hp) hD
    exact ⟨E, hE, h⟩
  obtain ⟨E₁, hE₁, hm₁⟩ := hmot S₁
  obtain ⟨E₃, hE₃, hm₃⟩ := hmot S₃
  obtain ⟨Err, hErr, h⟩ := ordered_motion hp D hW (e := e)
    (hlog_of_strips hp D S₁ S₂ hD) hE₁ hE₃ hm₁ hm₃
  refine ⟨D, Err, hErr, ?_⟩
  rw [redMat_eq]
  unfold indOp
  rw [← hWdef]
  exact h

/-- The right side of `eq:ordered-motion` without the error, as a function of `e`. -/
noncomputable def sixExpr (p : ℕ) (Z C Ct Cp : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (e : LambdaField⟦X⟧) : Matrix (Fin p) (Fin p) LambdaField⟦X⟧ :=
  phaseMat p (cycApply Z e) * C + phaseMat p (cycApply Ct e) * Z + Z * phaseMat p (cycApply Cp e) -
    Ct * phaseMat p (cycApply Z e) - Z * phaseMat p e * C - Ct * phaseMat p e * Z

/-- **`sixExpr` is linear in `e`.** -/
theorem sixExpr_sub_C_mul (Z C Ct Cp : Matrix (Fin p) (Fin p) LambdaField⟦X⟧)
    (a b : LambdaField⟦X⟧) (c : LambdaField) :
    sixExpr p Z C Ct Cp (a - PowerSeries.C c * b) =
      sixExpr p Z C Ct Cp a - (PowerSeries.C c : LambdaField⟦X⟧) • sixExpr p Z C Ct Cp b := by
  unfold sixExpr
  simp only [cycApply_arg_sub, cycApply_C_mul, phaseMat_sub, phaseMat_C_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, smul_add]
  abel

/-- The middle factor: `C M_W C = C` for `C = P M_{1/W}`. -/
theorem indOp_mid (hp : 0 < p) (S S₁ S₂ : AnyStrip LambdaField p jtSeries)
    (hW : constantCoeff (normW S₁ S₂) ≠ 0) :
    indOp S S₁ S₂ * phaseMat p (normW S₁ S₂) * indOp S S₁ S₂ = indOp S S₁ S₂ := by
  obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
  have hP := cycProj_idem hL (S.û_const_ne hp)
  unfold indOp
  have h1 : phaseMat p (normW S₁ S₂)⁻¹ * phaseMat p (normW S₁ S₂) = 1 := phaseMat_inv_mul hW
  calc cycProj S.L jtSeries S.û * phaseMat p (normW S₁ S₂)⁻¹ * phaseMat p (normW S₁ S₂) *
        (cycProj S.L jtSeries S.û * phaseMat p (normW S₁ S₂)⁻¹)
      = cycProj S.L jtSeries S.û * (phaseMat p (normW S₁ S₂)⁻¹ * phaseMat p (normW S₁ S₂)) *
        cycProj S.L jtSeries S.û * phaseMat p (normW S₁ S₂)⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = cycProj S.L jtSeries S.û * phaseMat p (normW S₁ S₂)⁻¹ := by
        rw [h1, Matrix.mul_one, hP]

/-- `C W = P 1`. -/
theorem cycApply_indOp_normW (hp : 0 < p) (S S₁ S₂ : AnyStrip LambdaField p jtSeries)
    (hW : constantCoeff (normW S₁ S₂) ≠ 0) :
    cycApply (indOp S S₁ S₂) (normW S₁ S₂) = if S.isInp then 0 else 1 := by
  unfold indOp
  rw [cycApply_mulMat, cycApply_phaseMat hp, PowerSeries.inv_mul_cancel _ hW,
    AnyStrip.cycApply_one hp S]

/-- **For `e = W` the right side of `eq:ordered-motion` is a scalar multiple of `Z`.** -/
theorem sixExpr_normW (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries) :
    ∃ κ : LambdaField,
      sixExpr p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂)
        (normW S₁ S₂) = (PowerSeries.C κ : LambdaField⟦X⟧) • redMat S₁ S₂ S₃ := by
  have hW : constantCoeff (normW S₁ S₂) ≠ 0 := by
    have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
    unfold normW
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  have m1 := indOp_mid hp S₁ S₁ S₂ hW
  have m3 := indOp_mid hp S₃ S₁ S₂ hW
  have hZ : cycApply (redMat S₁ S₂ S₃) (normW S₁ S₂) =
      cycApply (indOp S₁ S₁ S₂) (normW S₁ S₂) - cycApply (indOp S₃ S₁ S₂) (normW S₁ S₂) := by
    rw [redMat_eq, cycApply_sub]
  have hsc : ∀ S : AnyStrip LambdaField p jtSeries, ∃ a : LambdaField,
      cycApply (indOp S S₁ S₂) (normW S₁ S₂) = PowerSeries.C a := fun S =>
    ⟨if S.isInp then 0 else 1, by
      rw [cycApply_indOp_normW hp S S₁ S₂ hW]; split_ifs <;> simp⟩
  obtain ⟨a1, ha1⟩ := hsc S₁
  obtain ⟨a2, ha2⟩ := hsc S₂
  obtain ⟨a3, ha3⟩ := hsc S₃
  have hC : ∀ a : LambdaField, phaseMat p (PowerSeries.C a : LambdaField⟦X⟧) =
      (PowerSeries.C a : LambdaField⟦X⟧) • (1 : Matrix (Fin p) (Fin p) LambdaField⟦X⟧) := fun a => by
    have := phaseMat_C_mul (p := p) a 1
    simpa [phaseMat_one] using this
  refine ⟨a1 + a2 - 1, ?_⟩
  unfold sixExpr
  rw [hZ, ha1, ha2, ha3, redMat_eq]
  have m1' : indOp S₁ S₁ S₂ * (phaseMat p (normW S₁ S₂) * indOp S₁ S₁ S₂) = indOp S₁ S₁ S₂ := by
    rw [← Matrix.mul_assoc]; exact m1
  have m3' : indOp S₃ S₁ S₂ * (phaseMat p (normW S₁ S₂) * indOp S₃ S₁ S₂) = indOp S₃ S₁ S₂ := by
    rw [← Matrix.mul_assoc]; exact m3
  generalize indOp S₁ S₁ S₂ = C₁ at m1' ⊢
  generalize indOp S₃ S₁ S₂ = C₃ at m3' ⊢
  generalize indOp S₂ S₁ S₂ = C₂
  generalize phaseMat p (normW S₁ S₂) = M at m1' m3' ⊢
  simp only [phaseMat_sub, hC, map_add, map_sub, map_one, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc, m1', m3',
    sub_smul, add_smul, smul_sub, smul_add, one_smul]
  abel

/-- **`eq:ordered-motion` at `ℓ = 0`**: the right side at `e = 1` minus a scalar multiple of `Z`
(the scalar term of `eq:period-motion`). -/
theorem ordered_motion_zero (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries) :
    ∃ D : SkewRestorationClock.Ribbon.DerOn LambdaField, ∃ κ : LambdaField,
      ∃ Err : Matrix (Fin p) (Fin p) LambdaField⟦X⟧, DvdJ 3 Err ∧
      matD (serDer D) (redMat S₁ S₂ S₃) =
        sixExpr p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂)
          ((X : LambdaField⟦X⟧) ^ 0) -
        (PowerSeries.C κ : LambdaField⟦X⟧) • redMat S₁ S₂ S₃ + Err := by
  have hW : constantCoeff (normW S₁ S₂) ≠ 0 := by
    have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
    unfold normW
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  set W := normW S₁ S₂ with hWdef
  set c0 : LambdaField := constantCoeff (W⁻¹) with hc0
  have hc0W : c0 * constantCoeff W = 1 := by
    rw [hc0, ← map_mul, PowerSeries.inv_mul_cancel _ hW, map_one]
  have he0 : constantCoeff ((1 : LambdaField⟦X⟧) - PowerSeries.C c0 * W) = 0 := by
    rw [map_sub, map_mul, PowerSeries.constantCoeff_C, map_one, hc0W, sub_self]
  obtain ⟨D, Err, hErr, h⟩ := ordered_motion_strips_gen hp S₁ S₂ S₃ _ he0
  obtain ⟨κ, hκ⟩ := sixExpr_normW hp S₁ S₂ S₃
  refine ⟨D, c0 * κ, Err, hErr, ?_⟩
  have hlin := sixExpr_sub_C_mul (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂)
    (indOp S₂ S₁ S₂) 1 W c0
  rw [hκ, smul_smul, ← map_mul] at hlin
  rw [pow_zero]
  rw [h]
  unfold sixExpr at hlin ⊢
  rw [hlin]

end SkewRestorationClock.Domino
