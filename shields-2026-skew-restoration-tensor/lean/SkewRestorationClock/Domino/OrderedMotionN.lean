/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedMotionN.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.LevelsZero

/-!
# The motion of the individual operators through a measured degree

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `eq:ordered-motion`) when the logarithmic derivative of `W` is known only through
physical degree `N - 1` (`N ≤ 3p`): the error of the identity vanishes at the signed levels
`v ≤ N - p` (the series error lies at levels `≥ N`, and the left factor `P` lowers them by at most
`p - 1`).

* `motion_opN`, `ordered_motionN`: `motion_op`, `ordered_motion` with `hlog` through `N` and the
  error `LevelsZero (N - p)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

set_option maxHeartbeats 800000

open SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

/-- **The motion of one operator `C = P M_{1/W}`.** -/
theorem motion_opN (hp : 0 < p) (N : ℕ) (hN3 : N ≤ 3 * p) (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    {W e : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    {P P₁ P₂ : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hlog : ∀ n, n < N → coeff n (serD D W) =
      coeff n (W * (W⁻¹ * e - cycApply P₁ (W⁻¹ * e) - cycApply P₂ (W⁻¹ * e))))
    {E : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hE : DvdJ 3 E)
    (hmot : matD (serDer D) P = motMat P (W⁻¹ * e) + E) :
    ∃ Err, LevelsZero ((N : ℤ) - p) Err ∧
      matD (serDer D) (P * phaseMat p W⁻¹) =
        phaseMat p (cycApply (P * phaseMat p W⁻¹) e) * (P * phaseMat p W⁻¹) -
          (P * phaseMat p W⁻¹) * phaseMat p (cycApply (P * phaseMat p W⁻¹) e) -
          (P * phaseMat p W⁻¹) * phaseMat p e * (P * phaseMat p W⁻¹) +
          (P * phaseMat p W⁻¹) * phaseMat p (cycApply (P₁ * phaseMat p W⁻¹) e) +
          (P * phaseMat p W⁻¹) * phaseMat p (cycApply (P₂ * phaseMat p W⁻¹) e) + Err := by
  set Q := phaseMat p W⁻¹ with hQ
  set f := W⁻¹ * e with hf
  have hcyc : ∀ P' : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
      cycApply (P' * Q) e = cycApply P' f := fun P' => by
    rw [cycApply_mulMat, hQ, cycApply_phaseMat hp]
  -- the derivative of `Q`
  set g := f - cycApply P₁ f - cycApply P₂ f with hg
  have hQd : ∃ EQ, LevelsZero ((N : ℤ) - 1) EQ ∧ matD (serDer D) Q = -(Q * phaseMat p g) + EQ := by
    refine ⟨phaseMat p (serD D W⁻¹ + W⁻¹ * g), ?_, ?_⟩
    · refine LevelsZero.phaseMat hp (fun n hn => ?_)
      rw [serD_inv D hW, map_add]
      have hWW : W⁻¹ * W⁻¹ * W = W⁻¹ := by
        rw [mul_assoc, mul_comm W⁻¹ W, PowerSeries.mul_inv_cancel _ hW, mul_one]
      have : coeff n (-(W⁻¹ * W⁻¹ * serD D W) + W⁻¹ * g) = 0 := by
        have h1 : -(W⁻¹ * W⁻¹ * serD D W) + W⁻¹ * g = -(W⁻¹ * W⁻¹) * (serD D W - W * g) := by
          have : W⁻¹ * W⁻¹ * W * g = W⁻¹ * g := by rw [hWW]
          linear_combination (-1 : LambdaField⟦X⟧) * this + 0
        rw [h1]
        have hd : (X : LambdaField⟦X⟧) ^ N ∣ serD D W - W * g := by
          rw [PowerSeries.X_pow_dvd_iff]
          intro m hm
          rw [map_sub, hlog m hm, sub_self]
        obtain ⟨r, hr⟩ := hd
        rw [hr, ← mul_assoc, mul_comm _ (X ^ N), mul_assoc, coeff_X_pow_mul', if_neg (by omega)]
      exact this
    · rw [hQ, matD_phaseMat, serD_inv D hW, ← phaseMat_mul, ← phaseMat_neg, ← phaseMat_add]
      congr 1; ring
  obtain ⟨EQ, hEQ, hQd⟩ := hQd
  refine ⟨E * Q + P * EQ, ((LevelsZero.of_dvdJ hp (hE.mul_right Q)).mono (by
    have : (N : ℤ) ≤ 3 * p := by exact_mod_cast hN3
    push_cast; nlinarith)).add ((hEQ.mul_left hp P).mono (by omega)), ?_⟩
  rw [matD_mul, hmot, hQd, hcyc P, hcyc P₁, hcyc P₂]
  unfold motMat
  have hF : phaseMat p f = Q * phaseMat p e := by rw [hf, hQ, phaseMat_mul]
  have c1 : phaseMat p (cycApply P f) * Q = Q * phaseMat p (cycApply P f) := phaseMat_comm _ _
  have c2 : phaseMat p f * Q = Q * phaseMat p f := phaseMat_comm _ _
  have c3 : phaseMat p e * Q = Q * phaseMat p e := phaseMat_comm _ _
  have hGm : phaseMat p g = phaseMat p f - phaseMat p (cycApply P₁ f) - phaseMat p (cycApply P₂ f) := by
    rw [hg, phaseMat_sub, phaseMat_sub]
  rw [hGm, hF]
  generalize phaseMat p (cycApply P f) = a at c1 c2 ⊢
  generalize phaseMat p (cycApply P₁ f) = a₁
  generalize phaseMat p (cycApply P₂ f) = a₂
  generalize phaseMat p e = M at c3 ⊢
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, c1, c3]
  abel

/-- **`eq:ordered-motion`** for `Z = C₁ - C₃`, with `C_i = P_i M_{1/W}` and `e` the input. -/
theorem ordered_motionN (hp : 0 < p) (N : ℕ) (hN3 : N ≤ 3 * p) (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    {W e : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    {P₁ P₂ P₃ : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hlog : ∀ n, n < N → coeff n (serD D W) =
      coeff n (W * (W⁻¹ * e - cycApply P₁ (W⁻¹ * e) - cycApply P₂ (W⁻¹ * e))))
    {E₁ E₃ : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hE₁ : DvdJ 3 E₁) (hE₃ : DvdJ 3 E₃)
    (hm₁ : matD (serDer D) P₁ = motMat P₁ (W⁻¹ * e) + E₁)
    (hm₃ : matD (serDer D) P₃ = motMat P₃ (W⁻¹ * e) + E₃) :
    ∃ Err, LevelsZero ((N : ℤ) - p) Err ∧
      matD (serDer D) (P₁ * phaseMat p W⁻¹ - P₃ * phaseMat p W⁻¹) =
        phaseMat p (cycApply (P₁ * phaseMat p W⁻¹ - P₃ * phaseMat p W⁻¹) e) * (P₁ * phaseMat p W⁻¹) +
        phaseMat p (cycApply (P₃ * phaseMat p W⁻¹) e) * (P₁ * phaseMat p W⁻¹ - P₃ * phaseMat p W⁻¹) +
        (P₁ * phaseMat p W⁻¹ - P₃ * phaseMat p W⁻¹) * phaseMat p (cycApply (P₂ * phaseMat p W⁻¹) e) -
        (P₃ * phaseMat p W⁻¹) * phaseMat p (cycApply (P₁ * phaseMat p W⁻¹ - P₃ * phaseMat p W⁻¹) e) -
        (P₁ * phaseMat p W⁻¹ - P₃ * phaseMat p W⁻¹) * phaseMat p e * (P₁ * phaseMat p W⁻¹) -
        (P₃ * phaseMat p W⁻¹) * phaseMat p e * (P₁ * phaseMat p W⁻¹ - P₃ * phaseMat p W⁻¹) + Err := by
  obtain ⟨Err₁, hd₁, h₁⟩ := motion_opN hp N hN3 D hW hlog hE₁ hm₁
  obtain ⟨Err₃, hd₃, h₃⟩ := motion_opN hp N hN3 D hW hlog hE₃ hm₃
  refine ⟨Err₁ - Err₃, hd₁.sub hd₃, ?_⟩
  rw [matD_sub, h₁, h₃, cycApply_sub, phaseMat_sub]
  generalize phaseMat p (cycApply (P₁ * phaseMat p W⁻¹) e) = a₁
  generalize phaseMat p (cycApply (P₂ * phaseMat p W⁻¹) e) = a₂
  generalize phaseMat p (cycApply (P₃ * phaseMat p W⁻¹) e) = a₃
  generalize phaseMat p e = M
  generalize P₁ * phaseMat p W⁻¹ = C₁
  generalize P₃ * phaseMat p W⁻¹ = C₃
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc]
  abel

end SkewRestorationClock.Domino
