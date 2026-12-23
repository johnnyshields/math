/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/STestMotion.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.OrderedMotionN
import SkewRestorationClock.Domino.ReadSixZ
import SkewRestorationClock.Domino.JointMotion

/-!
# The two ordered-motion identities for one variation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`, `eq:ordered-motion`): "For `S` average `eq:ordered-motion` for `C - C̃` and
`C̃' - C'`.  They represent the same `Z` through the measured degrees."

Both identities are for one variation `D` of `f = W⁻¹ z^ℓ`, `W = normW S₁ S₂`, in the common gauge
`M_{1/W}`.  The first is `ordered_motion_strips_D`.  The second, for `(C̃', C')` with third list `C̃`,
needs the logarithmic derivative of `W` against `P₄, P₃` (not `P₁, P₂`): it holds through physical
degree `2p + w` because the paired projection identity does, and the error of the identity then
vanishes at the signed levels `v ≤ p + w + 1` (`LevelsZero`).

* `cycDelta_coeff_zero`: the paired projection identity on every input.
* `ordered_motion_strips_B`: the second identity, error `LevelsZero (p + w + 1)`.
* `ordered_reading_A`, `ordered_reading_B`: the readings of the two identities at an entry, with an
  integer reach `T`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The paired projection identity through physical degree `2p + w` holds on every input series. -/
theorem cycDelta_coeff_zero (hp : 0 < p) {w : ℕ} {Δ : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hΔ : ∀ k n, n ≤ 2 * p + w → coeff n (cycApply Δ (X ^ k)) = 0) (g : LambdaField⟦X⟧) {n : ℕ}
    (hn : n ≤ 2 * p + w) : coeff n (cycApply Δ g) = 0 := by
  rw [show cycApply Δ g = cycApply Δ (X ^ 0 * g) by simp, coeff_cycApply_series hp]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← coeff_cycApply_monomial hp Δ (0 + m) n, hΔ _ n hn, mul_zero]

/-- **The second ordered-motion identity**: for `(C̃', C')` with third list `C̃`, in the common gauge
and for the variation `D` of `f = W⁻¹ z^ℓ`; the error vanishes at the signed levels `≤ p + w + 1`. -/
theorem ordered_motion_strips_B (hp : 0 < p) {w : ℕ} (hw : w < p)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hPS : ∀ k n, n ≤ 2 * p + w →
      coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0)
    (ℓ : ℕ) (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ)) :
    ∃ Err : Matrix (Fin p) (Fin p) LambdaField⟦X⟧, LevelsZero ((p : ℤ) + w + 1) Err ∧
      matD (serDer D) (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) =
        phaseMat p (cycApply (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) (X ^ ℓ)) * indOp S₄ S₁ S₂ +
        phaseMat p (cycApply (indOp S₂ S₁ S₂) (X ^ ℓ)) * (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) +
        (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) * phaseMat p (cycApply (indOp S₃ S₁ S₂) (X ^ ℓ)) -
        indOp S₂ S₁ S₂ * phaseMat p (cycApply (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) (X ^ ℓ)) -
        (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) * phaseMat p (X ^ ℓ) * indOp S₄ S₁ S₂ -
        indOp S₂ S₁ S₂ * phaseMat p (X ^ ℓ) * (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) + Err := by
  have hW : constantCoeff (normW S₁ S₂) ≠ 0 := by
    have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by simp [constantCoeff_jtSeries]
    unfold normW
    rw [map_mul, map_mul]
    exact mul_ne_zero hH (mul_ne_zero (S₁.û_const_ne hp) (S₂.û_const_ne hp))
  set W := normW S₁ S₂ with hWdef
  set f : LambdaField⟦X⟧ := W⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ with hf
  have hN3 : 2 * p + w + 1 ≤ 3 * p := by omega
  have hmot : ∀ S : AnyStrip LambdaField p jtSeries, ∃ E : Matrix (Fin p) (Fin p) LambdaField⟦X⟧,
      DvdJ 3 E ∧ matD (serDer D) (cycProj S.L jtSeries S.û) =
        motMat (cycProj S.L jtSeries S.û) f + E := by
    intro S
    obtain ⟨C, I, hL⟩ := S.exists_paddedInverse
    obtain ⟨E, hE, h⟩ := cycProj_matD_motionJ hp 3 D hL S.isCycSignal (S.û_const_ne hp) hD
    exact ⟨E, hE, h⟩
  obtain ⟨E₄, hE₄, hm₄⟩ := hmot S₄
  obtain ⟨E₂, hE₂, hm₂⟩ := hmot S₂
  have h1 := hlog_of_strips hp D S₁ S₂ hD
  -- the logarithmic derivative of `W` against `P₄, P₃`, through physical degree `2p + w`
  have hlog : ∀ n, n < 2 * p + w + 1 → coeff n (serD D W) =
      coeff n (W * (f - cycApply (cycProj S₄.L jtSeries S₄.û) f -
        cycApply (cycProj S₃.L jtSeries S₃.û) f)) := by
    intro n hn
    rw [h1 n (by omega)]
    have hd : (X : LambdaField⟦X⟧) ^ (2 * p + w + 1) ∣
        cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
          cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) f := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      exact cycDelta_coeff_zero hp hPS f (by omega)
    obtain ⟨r, hr⟩ := hd
    have e : W * (f - cycApply (cycProj S₁.L jtSeries S₁.û) f -
        cycApply (cycProj S₂.L jtSeries S₂.û) f) =
        W * (f - cycApply (cycProj S₄.L jtSeries S₄.û) f -
          cycApply (cycProj S₃.L jtSeries S₃.û) f) - W * (X ^ (2 * p + w + 1) * r) := by
      rw [← hr]
      simp only [cycApply_sub, cycApply_add]
      ring
    have hz : coeff n (W * (X ^ (2 * p + w + 1) * r)) = 0 := by
      rw [show W * (X ^ (2 * p + w + 1) * r) = X ^ (2 * p + w + 1) * (W * r) by ring,
        coeff_X_pow_mul', if_neg (by omega)]
    rw [e, map_sub, hz, sub_zero]
  obtain ⟨Err, hErr, hid⟩ := ordered_motionN hp (2 * p + w + 1) hN3 D hW (e := (X : LambdaField⟦X⟧) ^ ℓ)
    hlog hE₄ hE₂ hm₄ hm₂
  refine ⟨Err, hErr.mono (by push_cast; omega), ?_⟩
  unfold indOp
  rw [← hWdef]
  exact hid

/-- **The reading of the first identity** (`C - C̃`) at the entry `(j, m)`, integer reach `T`. -/
theorem ordered_reading_A (hp : 0 < p) (S₁ S₂ S₃ : AnyStrip LambdaField p jtSeries)
    {h ℓ j m : ℕ} {T : ℤ} (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ < p) (hj : j < p) (hm : (m : ℤ) + h + T = j + ℓ)
    (hm3 : m < 3 * p) (hh : h ≤ 2 * p)
    (hZ : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (redMat S₁ S₂ S₃) v y = 0)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ)) :
    D (sLevel (redMat S₁ S₂ S₃) ((m : ℤ) - j) j) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        sixTerm p (redMat S₁ S₂ S₃) (indOp S₁ S₁ S₂) (indOp S₃ S₁ S₂) (indOp S₂ S₁ S₂) s
          ((h : ℤ) + T - s) ℓ j := by
  obtain ⟨Err, hErr, hid⟩ := ordered_motion_strips_D hp S₁ S₂ S₃ ℓ hℓ1 D hD
  have h1 := congrArg (fun M => coeff m (cycApply M (X ^ j))) hid
  simp only [cycApply_add, map_add] at h1
  rw [coeff_cycApply_dvdJ hp hErr hj (by omega), add_zero,
    read_sixZ hp hℓ hj hm hh hZ, coeff_cycApply_monomial hp, sLevel_matD hp] at h1
  exact h1

/-- **The reading of the second identity** (`C̃' - C'`, third list `C̃`) at the entry `(j, m)`,
valid at the signed levels `m - j ≤ p + w + 1`. -/
theorem ordered_reading_B (hp : 0 < p) {w : ℕ} (hw : w < p)
    (S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries)
    (hPS : ∀ k n, n ≤ 2 * p + w →
      coeff n (cycApply (cycProj S₁.L jtSeries S₁.û + cycProj S₂.L jtSeries S₂.û -
        cycProj S₃.L jtSeries S₃.û - cycProj S₄.L jtSeries S₄.û) (X ^ k)) = 0)
    {h ℓ j m : ℕ} {T : ℤ} (hℓ : ℓ < p) (hj : j < p) (hm : (m : ℤ) + h + T = j + ℓ)
    (hmj : (m : ℤ) - j ≤ (p : ℤ) + w + 1) (hh : h ≤ 2 * p)
    (hZ : ∀ v : ℤ, v < -(h : ℤ) → ∀ y : ℕ, sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) v y = 0)
    (D : SkewRestorationClock.Ribbon.DerOn LambdaField)
    (hD : IsVariation D (3 * p) jtSeries ((normW S₁ S₂)⁻¹ * (X : LambdaField⟦X⟧) ^ ℓ)) :
    D (sLevel (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) ((m : ℤ) - j) j) =
      ∑ s ∈ Finset.Icc (-((m : ℤ) + p)) (h : ℤ),
        sixTerm p (indOp S₄ S₁ S₂ - indOp S₂ S₁ S₂) (indOp S₄ S₁ S₂) (indOp S₂ S₁ S₂)
          (indOp S₃ S₁ S₂) s ((h : ℤ) + T - s) ℓ j := by
  obtain ⟨Err, hErr, hid⟩ := ordered_motion_strips_B hp hw S₁ S₂ S₃ S₄ hPS ℓ D hD
  have h1 := congrArg (fun M => coeff m (cycApply M (X ^ j))) hid
  simp only [cycApply_add, map_add] at h1
  rw [coeff_cycApply_monomial hp Err, hErr _ _ hmj, add_zero,
    read_sixZ hp hℓ hj hm hh hZ, coeff_cycApply_monomial hp, sLevel_matD hp] at h1
  exact h1

end SkewRestorationClock.Domino
