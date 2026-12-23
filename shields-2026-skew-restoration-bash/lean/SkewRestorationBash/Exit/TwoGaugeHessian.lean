/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The two-gauge Hessian (`a23hessian:physical-hessian`)

The quadratic part of the exact link quotient in the raws `x = (h_{tp+q})_{q ∈ J}` is
`xᵗ (Cᵗ R P_B G) x`.  The Hessian of a quadratic form is the matrix of the form plus its transpose,
with the factor two on the diagonal, which is `Cᵗ R P_B G + Gᵗ P_Bᵗ R C` for the reflection `R`.
With `C = G` and `P_{B*} = R P_Bᵗ R` this is `Gᵗ R (P_B + P_{B*}) G`.
-/

open MvPolynomial Matrix

namespace SkewRestorationBash

variable {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι]

/-- The quadratic form `xᵗ M x` in the coordinates `X i`. -/
noncomputable def quadraticForm (M : Matrix ι ι K) : MvPolynomial ι K :=
  ∑ i, ∑ j, C (M i j) * X i * X j

/-- **The Hessian of a quadratic form is the matrix plus its transpose** (the diagonal carries
the factor two). -/
theorem pderiv_quadraticForm (M : Matrix ι ι K) (v : ι) :
    pderiv v (quadraticForm M) = ∑ j, C (M v j) * X j + ∑ i, C (M i v) * X i := by
  unfold quadraticForm
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, pderiv_X, pderiv_C, Pi.single_apply,
    mul_zero, add_zero, zero_add]
  simp [mul_add, Finset.sum_add_distrib, mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    mul_assoc, mul_comm, mul_left_comm, add_comm]

theorem pderiv_pderiv_quadraticForm (M : Matrix ι ι K) (u v : ι) :
    pderiv u (pderiv v (quadraticForm M)) = C (M u v + M v u) := by
  rw [pderiv_quadraticForm]
  simp only [map_add, map_sum, Derivation.leibniz, smul_eq_mul, pderiv_X, pderiv_C, Pi.single_apply,
    mul_zero, add_zero, zero_add]
  simp [Finset.sum_ite_eq, Finset.sum_ite_eq', add_comm, map_add]

/-- **`a23hessian:physical-hessian`, matrix form.**  For a quadratic part `xᵗ (Cᵗ R P G) x` with
the reflection `R` symmetric, the Hessian entry is that of `Cᵗ R P G + Gᵗ Pᵗ R C`. -/
theorem physical_hessian_entry (R P G Cm : Matrix ι ι K) (hR : Rᵀ = R) (u v : ι) :
    pderiv u (pderiv v (quadraticForm (Cmᵀ * R * P * G))) =
      C ((Cmᵀ * R * P * G + Gᵀ * Pᵀ * R * Cm) u v) := by
  rw [pderiv_pderiv_quadraticForm]
  congr 1
  have : (Cmᵀ * R * P * G)ᵀ = Gᵀ * Pᵀ * R * Cm := by
    simp [Matrix.transpose_mul, hR, Matrix.mul_assoc]
  rw [Matrix.add_apply, ← this, Matrix.transpose_apply]

/-- **The symmetric specialization (`a23hessian:inverse-symbol`).**  With `C = G`, `R` an
involutive symmetric reflection and `P* = R Pᵗ R`, the matrix is `Gᵗ R (P + P*) G`. -/
theorem physical_hessian_symmetric (R P G : Matrix ι ι K) (hR : Rᵀ = R) (hRR : R * R = 1) :
    Gᵀ * R * P * G + Gᵀ * Pᵀ * R * G = Gᵀ * R * (P + R * Pᵀ * R) * G := by
  have h : Gᵀ * R * (R * Pᵀ * R) * G = Gᵀ * Pᵀ * R * G := by
    calc Gᵀ * R * (R * Pᵀ * R) * G = Gᵀ * (R * R) * Pᵀ * R * G := by
          simp only [Matrix.mul_assoc]
      _ = Gᵀ * Pᵀ * R * G := by rw [hRR, Matrix.mul_one]
  rw [Matrix.mul_add, Matrix.add_mul, h, Matrix.mul_assoc Gᵀ R P, Matrix.mul_assoc]

end SkewRestorationBash
