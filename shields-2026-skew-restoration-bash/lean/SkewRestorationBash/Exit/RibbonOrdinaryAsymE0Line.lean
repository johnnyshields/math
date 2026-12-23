/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# A gauge-conjugated rank-one matrix lies in the `e₀` line exactly when its column is the gauge's

For an invertible `G` and nonzero `y`, the matrix `G⁻¹ (x yᵀ) G` has every row but row `0` zero
exactly when `x` is a multiple of the first column of `G`.
-/

open scoped Matrix

namespace SkewRestorationBash

variable {n : ℕ} {K : Type*} [Field K]

/-- The conjugate of a rank-one matrix is the rank-one matrix of the conjugated factors. -/
theorem conj_vecMulVec (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hG : IsUnit G)
    (x y : Fin (n + 1) → K) :
    G⁻¹ * Matrix.vecMulVec x y * G = Matrix.vecMulVec (G⁻¹ *ᵥ x) (y ᵥ* G) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

/-- Reduction: rows other than `0` of `G⁻¹ (x yᵀ) G` vanish iff `x` is a multiple of `G e₀`. -/
theorem rowsne0_zero_iff_x_mem_span_g (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (hG : IsUnit G)
    (x y : Fin (n + 1) → K) (hy : y ≠ 0) :
    (∀ i j, i ≠ 0 → (G⁻¹ * Matrix.vecMulVec x y * G) i j = 0) ↔
      ∃ c : K, x = c • (G *ᵥ Pi.single 0 1) := by
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hyG : y ᵥ* G ≠ 0 := by
    intro h
    apply hy
    have : y ᵥ* G ᵥ* G⁻¹ = 0 := by rw [h]; simp
    rwa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv G hdet, Matrix.vecMul_one] at this
  rw [conj_vecMulVec G hG]
  constructor
  · intro h
    obtain ⟨j, hj⟩ : ∃ j, (y ᵥ* G) j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hyG (funext hc)
    have hz : ∀ i, i ≠ 0 → (G⁻¹ *ᵥ x) i = 0 := by
      intro i hi
      have := h i j hi
      rw [Matrix.vecMulVec_apply] at this
      exact (mul_eq_zero.mp this).resolve_right hj
    have hv : G⁻¹ *ᵥ x = (G⁻¹ *ᵥ x) 0 • Pi.single 0 1 := by
      funext i
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hz i hi, Pi.single_apply, hi]
    obtain ⟨c, hc⟩ : ∃ c : K, G⁻¹ *ᵥ x = c • Pi.single 0 1 := ⟨_, hv⟩
    refine ⟨c, ?_⟩
    calc x = G *ᵥ (G⁻¹ *ᵥ x) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hdet, Matrix.one_mulVec]
      _ = _ := by rw [hc, Matrix.mulVec_smul]
  · rintro ⟨c, hc⟩ i j hi
    have : G⁻¹ *ᵥ x = c • Pi.single 0 1 := by
      rw [hc, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hdet,
        Matrix.one_mulVec]
    rw [Matrix.vecMulVec_apply, this]
    simp [Pi.single_apply, hi]

end SkewRestorationBash
