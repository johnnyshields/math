/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/JointMotion.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.JointInterface
import SkewRestorationClock.Domino.OrderedLead5

/-!
# The reading of `eq:ordered-motion` with a prescribed derivation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`sec:individual`, `lem:joint-transfer`): "For `S` average `eq:ordered-motion` for `C - C̃` and
`C̃' - C'`."  Averaging needs one derivation `∂` for both identities, with
`∂ H = H f`, `f = e_ℓ / W`.

* `ordered_motion_strips_D`: `ordered_motion_strips` for a given variation `D` of
  `f = W⁻¹ z^ℓ`, `W = normW S₁ S₂`.
* `ordered_reading_unif_D`: its reading at the levels, for the given `D`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- **`eq:ordered-motion` for the strips, for a prescribed variation.** -/
theorem ordered_motion_strips_D (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries) (ℓ : ℕ)
    (hℓ : 1 ≤ ℓ) (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ)) :
    ∃ Err : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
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
  refine ⟨Err, hErr, ?_⟩
  rw [redMat_eq]
  unfold indOp
  rw [← hWdef]
  exact h

/-- **The reading of `eq:ordered-motion` at the levels, for a prescribed variation.** -/
theorem ordered_reading_unif_D (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries)
    {h T ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ < p) (hh : h ≤ 2 * p)
    (hZ : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (redMat S₁ S₂ S₃) v y = 0)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ)) :
    ∀ (j m : ℕ), j < p → m + h + T = j + ℓ → m < 3 * p →
      D (sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j) =
        ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
          sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂) s
            ((h : ℤ) + T - s) ℓ j := by
  obtain ⟨Err, hErr, hid⟩ := ordered_motion_strips_D hp S₁ S₂ S₃ ℓ hℓ1 D hD
  intro j m hj hm hm3
  have h1 := congrArg (fun M => coeff m (cycApply M (X ^ j))) hid
  simp only [cycApply_add, map_add] at h1
  rw [coeff_cycApply_dvdJ hp hErr hj (by omega), add_zero,
    read_six hp hℓ hj hm hh hZ, coeff_cycApply_monomial hp, sLevel_matD hp] at h1
  exact h1

end SkewRestorationClock.Domino
