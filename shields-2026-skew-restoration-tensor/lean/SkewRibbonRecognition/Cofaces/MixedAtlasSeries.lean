-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedAtlasSeries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedAtlasSeries.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedAtlasSeries.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedTruncation

/-!
# The series identities of the atlas bridge

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("`G' = [Q^p C^{1-p}]_{<M}`,
`P' = [Q^{p+1} C^{-p}]_{<M}`"): with `R` the letter series, `N` the numerator and `C` the coframe of
the own atlas, `R ≡ N C⁻¹ (mod z^M)`.  If `G' ≡ (R/R₀)^p C` then `[R G']_{<M} = R₀ [T]_{<M}` for
the atlas series `T = (N/R₀)^{p+1} C^{-p}`, and for negative exponents `G' ≡ T`.

* `Cong.trans'`, `row_series`, `col_series`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries

variable {F : Type*} [Field F]

theorem Cong.trans' {M : ℕ} {x y z : PowerSeries F} (h1 : Cong M x y) (h2 : Cong M y z) :
    Cong M x z := by
  unfold Cong at *
  have : x - z = (x - y) + (y - z) := by ring
  rw [this]
  exact dvd_add h1 h2

theorem Cong.symm' {M : ℕ} {x y : PowerSeries F} (h : Cong M x y) : Cong M y x := by
  unfold Cong at *
  have : y - x = -(x - y) := by ring
  rw [this]
  exact (dvd_neg).mpr h

/-- **The row series identity.** -/
theorem row_series (M p : ℕ) (R N Cv G T : PowerSeries F) (hR0 : constantCoeff R ≠ 0)
    (hCv : constantCoeff Cv = 1)
    (hRN : Cong M R (N * Cv⁻¹))
    (hG : Cong M G ((PowerSeries.C (constantCoeff R)⁻¹ * R) ^ p * Cv))
    (hT : Cv ^ p * T = (PowerSeries.C (constantCoeff R)⁻¹ * N) ^ (p + 1)) :
    ∀ n < M, coeff n (R * G) = constantCoeff R * coeff n T := by
  intro n hn
  set r0 := constantCoeff R with hr0
  set c : PowerSeries F := PowerSeries.C r0⁻¹ with hc
  set u := Cv⁻¹ with hu
  have hCu : Cv * u = 1 := PowerSeries.mul_inv_cancel _ (by rw [hCv]; exact one_ne_zero)
  have hcr : (PowerSeries.C r0) * c = 1 := by
    rw [hc, ← map_mul, mul_inv_cancel₀ hR0, map_one]
  have h1 : Cong M (R * G) (R * ((c * R) ^ p * Cv)) :=
    cong_mul (Cong.refl' R) hG
  have h2 : Cong M (c * R) (c * N * u) := by
    have := cong_mul (Cong.refl' c) hRN
    simpa [mul_assoc] using this
  have h3 : Cong M (R * ((c * R) ^ p * Cv)) (PowerSeries.C r0 * ((c * N * u) ^ (p + 1) * Cv)) := by
    have e : R * ((c * R) ^ p * Cv) = PowerSeries.C r0 * ((c * R) ^ (p + 1) * Cv) := by
      have : R = PowerSeries.C r0 * (c * R) := by
        rw [← mul_assoc, hcr, one_mul]
      calc R * ((c * R) ^ p * Cv) = (PowerSeries.C r0 * (c * R)) * ((c * R) ^ p * Cv) := by
            rw [← this]
        _ = _ := by ring
    rw [e]
    exact cong_mul (Cong.refl' _) (cong_mul (cong_pow h2 _) (Cong.refl' Cv))
  have h4 : PowerSeries.C r0 * ((c * N * u) ^ (p + 1) * Cv) = PowerSeries.C r0 * T := by
    have hpow : (Cv * u) ^ (p + 1) = 1 := by rw [hCu, one_pow]
    calc PowerSeries.C r0 * ((c * N * u) ^ (p + 1) * Cv)
        = PowerSeries.C r0 * (((c * N) ^ (p + 1)) * u ^ (p + 1) * Cv) := by ring
      _ = PowerSeries.C r0 * ((Cv ^ p * T) * u ^ (p + 1) * Cv) := by rw [← hT]
      _ = PowerSeries.C r0 * T * (Cv * u) ^ (p + 1) := by ring
      _ = PowerSeries.C r0 * T := by rw [hpow, mul_one]
  have := cong_iff.mp (h1.trans' (h3.trans' (by rw [h4]; exact Cong.refl' _))) n hn
  rw [this, PowerSeries.coeff_C_mul]

/-- **The column series identity** (`p = -m`). -/
theorem col_series (M m : ℕ) (R N Cv G T : PowerSeries F) (hR0 : constantCoeff R ≠ 0)
    (hCv : constantCoeff Cv = 1) (hN : constantCoeff N = constantCoeff R)
    (hRN : Cong M R (N * Cv⁻¹))
    (hG : Cong M G (((PowerSeries.C (constantCoeff R)⁻¹ * R) ^ m)⁻¹ * Cv))
    (hT : (PowerSeries.C (constantCoeff R)⁻¹ * N) ^ m * T = Cv ^ (m + 1)) :
    ∀ n < M, coeff n G = coeff n T := by
  intro n hn
  set r0 := constantCoeff R with hr0
  set c : PowerSeries F := PowerSeries.C r0⁻¹ with hc
  set u := Cv⁻¹ with hu
  have hCu : Cv * u = 1 := PowerSeries.mul_inv_cancel _ (by rw [hCv]; exact one_ne_zero)
  have hcr0 : constantCoeff (c * R) = 1 := by
    rw [hc, map_mul, PowerSeries.constantCoeff_C, inv_mul_cancel₀ hR0]
  have hcn0 : constantCoeff (c * N) = 1 := by
    rw [hc, map_mul, PowerSeries.constantCoeff_C, hN, inv_mul_cancel₀ hR0]
  have h2 : Cong M (c * R) (c * N * u) := by
    have := cong_mul (Cong.refl' c) hRN
    simpa [mul_assoc] using this
  -- `Q := c N` is a unit
  set Q := c * N with hQ
  have hQ0 : constantCoeff Q = 1 := hcn0
  have hQi : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hQ0]; exact one_ne_zero)
  have hcr0' : constantCoeff (c * R) ≠ 0 := by rw [hcr0]; exact one_ne_zero
  have hQu0 : constantCoeff (Q * u) ≠ 0 := by
    rw [map_mul]
    have : constantCoeff u = 1 := by
      have := congrArg constantCoeff hCu
      rw [map_mul, hCv, one_mul, map_one] at this
      exact this
    rw [hQ0, this]; norm_num
  have h3 : Cong M ((c * R) ^ m)⁻¹ ((Q * u) ^ m)⁻¹ :=
    cong_inv (by rw [map_pow, hcr0]; simp) (by rw [map_pow]; exact pow_ne_zero _ hQu0)
      (cong_pow h2 m)
  have h4 : Cong M G (((Q * u) ^ m)⁻¹ * Cv) := hG.trans' (cong_mul h3 (Cong.refl' Cv))
  have h5 : ((Q * u) ^ m)⁻¹ * Cv = T := by
    have hQm : Q ^ m * T = Cv ^ (m + 1) := hT
    have hqu : ((Q * u) ^ m) * ((Q * u) ^ m)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by rw [map_pow]; exact pow_ne_zero _ hQu0)
    have e1 : ((Q * u) ^ m) * T = Cv := by
      calc ((Q * u) ^ m) * T = u ^ m * (Q ^ m * T) := by ring
        _ = u ^ m * Cv ^ (m + 1) := by rw [hQm]
        _ = (u * Cv) ^ m * Cv := by ring
        _ = Cv := by rw [mul_comm u Cv, hCu, one_pow, one_mul]
    calc ((Q * u) ^ m)⁻¹ * Cv = ((Q * u) ^ m)⁻¹ * (((Q * u) ^ m) * T) := by rw [e1]
      _ = (((Q * u) ^ m) * ((Q * u) ^ m)⁻¹) * T := by ring
      _ = T := by rw [hqu, one_mul]
  rw [h5] at h4
  exact cong_iff.mp h4 n hn

end SkewRibbonRecognition
