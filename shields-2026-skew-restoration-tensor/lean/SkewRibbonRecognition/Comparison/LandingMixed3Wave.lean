-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed3Wave.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed3Wave.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed3Wave.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.TwoKindCrossing
import SkewRibbonRecognition.Comparison.LandingMixed3Row

/-!
# The high wave on the mixed record and residual

Formalizes `shields-2026-skew-ribbon-recognition.tex`, proof of `ph:finite-block`: "the high
variation is exactly `u^{M-b}` times the complete fine variation, by `dD⁻¹ = -D⁻¹ (dD) D⁻¹`", for
the mixed record `ℓ = e_σ^T D_s⁻¹` and residual `Θ = ℓ ℋ_{B₀ - d}`.

* `serDer_mixedEll_wave`: the variation of `ℓ` under a high wave of cutoff depth `c` is `u^c`
  times its variation under the fine coordinate.
* `serDer_mixedTheta_wave`: the same for `Θ`.
* `coeff_serDer_mixedEll_wave`: the coefficient form.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {K : Type*} [CommRing K] [Algebra ℚ K] {k : ℕ}

/-- **The high wave on the mixed record is `u^c` times the fine variation.** -/
theorem serDer_mixedEll_wave (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ b : Fin k) :
    serDer d (mixedEll h r B₀ C₀ σ b) = (X : K⟦X⟧) ^ c * serDer d₀ (mixedEll h r B₀ C₀ σ b) := by
  set D := fixedBlock h r B₀ C₀
  have hDv : D.map (serDer d) = (X : K⟦X⟧) ^ c • fixedBlock g r B₀ (fun c' => C₀ c' + i) :=
    serDer_fixedBlock_pulse d h g r c i hg hd B₀ C₀ hBC
  have hDv₀ : D.map (serDer d₀) = (X : K⟦X⟧) ^ 0 • fixedBlock g r B₀ (fun c' => C₀ c' + i) :=
    serDer_fixedBlock_pulse d₀ h g r 0 i hg (fun m => by rw [hd₀]; simp) B₀ C₀ hBC
  have h1 := derivation_inv (serDer d) D hD
  have h2 := derivation_inv (serDer d₀) D hD
  simp only [derMatrix, hDv] at h1
  simp only [derMatrix, hDv₀] at h2
  have := congrFun (congrFun h1 σ) b
  have this₀ := congrFun (congrFun h2 σ) b
  simp only [mixedEll]
  rw [show serDer d ((fixedBlock h r B₀ C₀)⁻¹ σ b) = (D⁻¹.map (serDer d)) σ b from rfl,
    show serDer d₀ ((fixedBlock h r B₀ C₀)⁻¹ σ b) = (D⁻¹.map (serDer d₀)) σ b from rfl, h1, h2]
  simp only [Matrix.neg_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
    pow_zero, one_smul]
  ring

/-- The coefficient form of `serDer_mixedEll_wave`. -/
theorem coeff_serDer_mixedEll_wave (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ b : Fin k) (n : ℕ) :
    d (coeff n (mixedEll h r B₀ C₀ σ b))
      = if c ≤ n then d₀ (coeff (n - c) (mixedEll h r B₀ C₀ σ b)) else 0 := by
  have hc := congrArg (coeff n) (serDer_mixedEll_wave d d₀ h g r c i hg hd hd₀ B₀ C₀ hBC hD σ b)
  simp only [coeff_serDer, coeff_X_pow_mul'] at hc
  exact hc

/-- **The high wave on the mixed residual is `u^c` times the fine variation.** -/
theorem serDer_mixedTheta_wave (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (hBC : ∀ b c', B₀ b - C₀ c' - i < r)
    (hD : IsUnit (fixedBlock h r B₀ C₀).det) (σ : Fin k) (x : ℤ)
    (hx : ∀ b, B₀ b - x - i < r) :
    serDer d (mixedTheta h r B₀ C₀ σ x)
      = (X : K⟦X⟧) ^ c * serDer d₀ (mixedTheta h r B₀ C₀ σ x) := by
  have hR : ∀ y, y - i < r → serDer d (respSeries h r y) = X ^ c * serDer d₀ (respSeries h r y) :=
    fun y hy => by
      rw [serDer_respSeries_pulse d h g r c i hg hd y hy,
        serDer_respSeries_pulse d₀ h g r 0 i hg (fun m => by rw [hd₀]; simp) y hy, pow_zero,
        one_mul]
  unfold mixedTheta
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, serDer_mixedEll_wave d d₀ h g r c i hg hd
    hd₀ B₀ C₀ hBC hD σ, hR _ (hx _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

end SkewRibbonRecognition.Comparison
