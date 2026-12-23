/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OrderedMotion3.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Domino.OrderedMotion2

/-!
# The motion of `Z` for the strips of a lift context

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `lem:ordered-step`, `eq:ordered-motion`).

`hlog_of_strips`: `∂ log W = f - P₁ f - P₂ f` through degree `3p - 1`, for `W = 𝓗 û₁ û₂`.
`ordered_motion_strips`: for `ℓ ≥ 1` there is a derivation `∂` and an error divisible by `t³` with
`∂ Z = M_{Z e} C + M_{C̃ e} Z + Z M_{C' e} - C̃ M_{Z e} - Z M_e C - C̃ M_e Z`, `e = z^ℓ`, where
`C = P₁ M_{1/W}`, `C̃ = P₃ M_{1/W}`, `C' = P₂ M_{1/W}`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix

variable {p : ℕ}

theorem ofPhases_neg (v : Fin p → LambdaField⟦X⟧) : ofPhases p (-v) = -ofPhases p v := by
  have := ofPhases_add (p := p) v (-v)
  rw [add_neg_cancel, ofPhases_zero] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem coeff_ofPhases_zero (hp : 0 < p) (J : ℕ) (ρ : Fin p → LambdaField⟦X⟧)
    (h : ∀ i, (X : LambdaField⟦X⟧) ^ J ∣ ρ i) :
    (X : LambdaField⟦X⟧) ^ (J * p) ∣ ofPhases p ρ := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro n hn
  have hm : n % p < p := Nat.mod_lt _ hp
  have h1 := (PowerSeries.X_pow_dvd_iff.mp (h (⟨n % p, hm⟩ : Fin p))) (n / p) (by
    rw [Nat.div_lt_iff_lt_mul hp]; exact hn)
  have h2 : coeff (n / p) (phase p (ofPhases p ρ) (⟨n % p, hm⟩ : Fin p)) = coeff n (ofPhases p ρ) := by
    rw [coeff_phase, show n / p * p + n % p = n by rw [mul_comm]; exact Nat.div_add_mod n p]
  rw [← h2]
  have := congrFun (phaseVec_ofPhases ρ) (⟨n % p, hm⟩ : Fin p)
  simp only [phaseVec] at this
  rw [this]; exact h1

theorem hlog_of_strips (hp : 0 < p) (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (S₁ S₂ : AnyStrip LambdaField p jtSeries) {f : LambdaField⟦X⟧}
    (hD : IsVariation D (3 * p) jtSeries f) :
    ∀ n, n < 3 * p → coeff n (serD D (normW S₁ S₂)) =
      coeff n (normW S₁ S₂ * (f - cycApply (cycProj S₁.L jtSeries S₁.û) f -
        cycApply (cycProj S₂.L jtSeries S₂.û) f)) := by
  have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
  have hlogu : ∀ S : AnyStrip LambdaField p jtSeries, ∃ r : LambdaField⟦X⟧,
      (X : LambdaField⟦X⟧) ^ (3 * p) ∣ r ∧
      serD D S.û = S.û * (-(cycApply (cycProj S.L jtSeries S.û) f) + r) := by
    intro S
    obtain ⟨ρ, hρ, hq⟩ := cyc_partial_log_mod D 3 hD S.isCycSignal
    refine ⟨ofPhases p ρ, coeff_ofPhases_zero hp 3 ρ hρ, ?_⟩
    have h1 : serD D S.û * S.û⁻¹ = -(cycApply (cycProj S.L jtSeries S.û) f) + ofPhases p ρ := by
      have := congrArg (ofPhases p) hq
      rw [ofPhases_phaseVec hp, ofPhases_add, ofPhases_neg] at this
      exact this
    have hu := PowerSeries.mul_inv_cancel S.û (S.û_const_ne hp)
    have h3 : S.û * (serD D S.û * S.û⁻¹) = serD D S.û := by
      rw [show S.û * (serD D S.û * S.û⁻¹) = (S.û * S.û⁻¹) * serD D S.û by ring, hu, one_mul]
    rw [← h1, h3]
  obtain ⟨r₁, hr₁, e₁⟩ := hlogu S₁
  obtain ⟨r₂, hr₂, e₂⟩ := hlogu S₂
  have hs₀ : (X : LambdaField⟦X⟧) ^ (3 * p) ∣ serD D jtSeries - jtSeries * f := by
    rw [PowerSeries.X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hD m hm, sub_self]
  have key : serD D (normW S₁ S₂) - normW S₁ S₂ * (f - cycApply (cycProj S₁.L jtSeries S₁.û) f -
      cycApply (cycProj S₂.L jtSeries S₂.û) f) =
      (S₁.û * S₂.û) * (serD D jtSeries - jtSeries * f) +
        normW S₁ S₂ * r₁ + normW S₁ S₂ * r₂ := by
    unfold normW
    rw [serD_mul, serD_mul, e₁, e₂]
    ring
  have hd : (X : LambdaField⟦X⟧) ^ (3 * p) ∣ serD D (normW S₁ S₂) - normW S₁ S₂ *
      (f - cycApply (cycProj S₁.L jtSeries S₁.û) f - cycApply (cycProj S₂.L jtSeries S₂.û) f) := by
    rw [key]
    exact dvd_add (dvd_add (Dvd.dvd.mul_left hs₀ _) (Dvd.dvd.mul_left hr₁ _))
      (Dvd.dvd.mul_left hr₂ _)
  intro n hn
  have := (PowerSeries.X_pow_dvd_iff.mp hd) n hn
  rw [map_sub] at this
  exact sub_eq_zero.mp this

/-- **`eq:ordered-motion` for the strips of a lift context.** -/
theorem ordered_motion_strips (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) :
    ∃ D : SkewRestorationClock.Ribbon.DerOn LambdaField, ∃ Err : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
      DvdJ 3 Err ∧
      matD (serDer D) (redMat S₁ S₂ S₃) =
        phaseMat p (cycApply (redMat S₁ S₂ S₃) (X ^ ℓ)) * indOp S₁ S₁ S₂ +
        phaseMat p (cycApply (indOp S₃ S₁ S₂) (X ^ ℓ)) * redMat S₁ S₂ S₃ +
        redMat S₁ S₂ S₃ * phaseMat p (cycApply (indOp S₂ S₁ S₂) (X ^ ℓ)) -
        indOp S₃ S₁ S₂ * phaseMat p (cycApply (redMat S₁ S₂ S₃) (X ^ ℓ)) -
        redMat S₁ S₂ S₃ * phaseMat p (X ^ ℓ) * indOp S₁ S₁ S₂ -
        indOp S₃ S₁ S₂ * phaseMat p (X ^ ℓ) * redMat S₁ S₂ S₃ + Err := by
  have hW : constantCoeff (normW S₁ S₂) ≠ 0 := by
    have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
    unfold normW
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  set W := normW S₁ S₂ with hWdef
  have hf0 : constantCoeff (W⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ) = 0 := by
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), mul_zero]
  obtain ⟨D, hD⟩ := exists_variation_series (3 * p) (W⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ) hf0
  have hmot : ∀ S : AnyStrip LambdaField p jtSeries, ∃ E : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
      DvdJ 3 E ∧ matD (serDer D) (cycProj S.L jtSeries S.û) =
        motMat (cycProj S.L jtSeries S.û) (W⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ) + E := by
    intro S
    obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
    obtain ⟨E, hE, h⟩ := cycProj_matD_motionJ hp 3 D hL S.isCycSignal (S.û_const_ne hp) hD
    exact ⟨E, hE, h⟩
  obtain ⟨E₁, hE₁, hm₁⟩ := hmot S₁
  obtain ⟨E₃, hE₃, hm₃⟩ := hmot S₃
  obtain ⟨Err, hErr, h⟩ := ordered_motion hp D hW (e := (X : LambdaField⟦X⟧) ^ ℓ)
    (hlog_of_strips hp D S₁ S₂ hD) hE₁ hE₃ hm₁ hm₃
  refine ⟨D, Err, hErr, ?_⟩
  rw [redMat_eq]
  unfold indOp
  rw [← hWdef]
  exact h

end SkewRestorationClock.Domino
