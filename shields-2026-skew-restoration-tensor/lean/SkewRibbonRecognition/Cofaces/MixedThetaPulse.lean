-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedThetaPulse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedThetaPulse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedThetaPulse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.PulseVariation
import SkewRibbonRecognition.Comparison.WaveCrossing

/-!
# The variation of the mixed contact residual under an outside pulse

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-whole-gradient` ("a genuine high
wave at cutoff `a` shifts the complete native variation by `u^{M-a}`"): the mixed contact residual
`Θ_β = ℓ ℋ_{B₀ - β}`, `ℓ = e_σᵀ D(u)⁻¹`, varies under a high pulse by `u^c` times its variation
under the fine pulse.

* `serDer_mixedTheta_pulse`: `∂ Θ_β = u^c Ξ`, `Ξ` independent of the pulse count `c`.
* `coeff_serDer_mixedTheta_wave`: the coefficient form `∂ [u^n] Θ_β = [c ≤ n] ∂₀ [u^{n - c}] Θ_β`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries Matrix

variable {K : Type*} [CommRing K] [Algebra ℚ K] {k : ℕ}

/-- The pulse-independent factor of the variation of `Θ_β`. -/
noncomputable def mixedThetaXi (h g : ℤ → K) (r : ℕ) (i β : ℤ) (B₀ C₀ : Fin k → ℤ) (σ : Fin k) :
    K⟦X⟧ :=
  (∑ b, mixedEll h r B₀ C₀ σ b * respSeries g r (B₀ b - (β + i))) -
    ∑ x, ∑ y, ∑ b, (fixedBlock h r B₀ C₀)⁻¹ σ x *
      fixedBlock g r B₀ (fun c' => C₀ c' + i) x y * (fixedBlock h r B₀ C₀)⁻¹ y b *
        respSeries h r (B₀ b - β)

/-- **The pulse on the mixed contact residual.** -/
theorem serDer_mixedTheta_pulse (d : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i β : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (hBC : ∀ b c', B₀ b - C₀ c' - i < r)
    (hβ : ∀ b, B₀ b - β - i < r) (hD : IsUnit (fixedBlock h r B₀ C₀).det) :
    serDer d (mixedTheta h r B₀ C₀ σ β) = (X : K⟦X⟧) ^ c * mixedThetaXi h g r i β B₀ C₀ σ := by
  set D := fixedBlock h r B₀ C₀
  set E := fixedBlock g r B₀ (fun c' => C₀ c' + i)
  have hDv : D.map (serDer d) = (X : K⟦X⟧) ^ c • E :=
    serDer_fixedBlock_pulse d h g r c i hg hd B₀ C₀ hBC
  have hinv : D⁻¹.map (serDer d) = -(D⁻¹ * ((X : K⟦X⟧) ^ c • E) * D⁻¹) := by
    have := derivation_inv (serDer d) D hD
    simpa only [derMatrix, hDv] using this
  have hρ : ∀ b, serDer d (respSeries h r (B₀ b - β)) =
      (X : K⟦X⟧) ^ c * respSeries g r (B₀ b - (β + i)) := fun b => by
    rw [serDer_respSeries_pulse d h g r c i hg hd _ (hβ b), show B₀ b - β - i = B₀ b - (β + i) by ring]
  have hlin : ∀ σ' b, serDer d (D⁻¹ σ' b) = -((X : K⟦X⟧) ^ c *
      ∑ x, ∑ y, D⁻¹ σ' x * E x y * D⁻¹ y b) := fun σ' b => by
    have := congrFun (congrFun hinv σ') b
    simp only [Matrix.map_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul] at this
    rw [this]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have e1 : ∀ F : Fin k → Fin k → Fin k → K⟦X⟧,
      ∑ x, ∑ y, ∑ b, F x y b = ∑ b, ∑ x, ∑ y, F x y b := fun F => by
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_comm), Finset.sum_comm]
  have hS : ∀ b, ∑ x, ∑ y, D⁻¹ σ x * E x y * D⁻¹ y b * respSeries h r (B₀ b - β)
      = (∑ x, ∑ y, D⁻¹ σ x * E x y * D⁻¹ y b) * respSeries h r (B₀ b - β) := fun b => by
    simp_rw [Finset.sum_mul]
  change serDer d (∑ b, D⁻¹ σ b * respSeries h r (B₀ b - β)) = (X : K⟦X⟧) ^ c *
    ((∑ b, D⁻¹ σ b * respSeries g r (B₀ b - (β + i))) -
      ∑ x, ∑ y, ∑ b, D⁻¹ σ x * E x y * D⁻¹ y b * respSeries h r (B₀ b - β))
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, hρ, hlin]
  rw [e1 (fun x y b => D⁻¹ σ x * E x y * D⁻¹ y b * respSeries h r (B₀ b - β))]
  simp only [hS]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by ring

/-- **The high wave shifts the complete variation of `Θ_β` by `u^c`.** -/
theorem coeff_serDer_mixedTheta_wave (d d₀ : Derivation ℚ K K) (h g : ℤ → K) (r c : ℕ) (i β : ℤ)
    (hg : ∀ m, m < 0 → g m = 0) (hd : ∀ m, d (h m) = g (m - ((c : ℤ) * r + i)))
    (hd₀ : ∀ m, d₀ (h m) = g (m - i))
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (hBC : ∀ b c', B₀ b - C₀ c' - i < r)
    (hβ : ∀ b, B₀ b - β - i < r) (hD : IsUnit (fixedBlock h r B₀ C₀).det) (n : ℕ) :
    d (coeff n (mixedTheta h r B₀ C₀ σ β))
      = if c ≤ n then d₀ (coeff (n - c) (mixedTheta h r B₀ C₀ σ β)) else 0 := by
  have h1 := serDer_mixedTheta_pulse d h g r c i β hg hd B₀ C₀ σ hBC hβ hD
  have h2 := serDer_mixedTheta_pulse d₀ h g r 0 i β hg (fun m => by rw [hd₀]; simp) B₀ C₀ σ hBC
    hβ hD
  rw [← coeff_serDer, h1, ← coeff_serDer d₀, h2, pow_zero, one_mul, coeff_X_pow_mul']

end SkewRibbonRecognition.Comparison
