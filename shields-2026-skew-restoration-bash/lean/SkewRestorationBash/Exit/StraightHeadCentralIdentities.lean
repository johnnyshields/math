/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadRatioConst

/-!
# The paired central identities from equal logarithmic derivatives

`a27central:identities` states, for boards `B_j`, `B_{M-1-j}` and the child-central board `𝒞`,
`det B_j · det B_{M-1-j} = (det 𝒞)²` and `rk B_j + rk B_{M-1-j} = 2 rk 𝒞`.

The determinant identity follows from the logarithmic-derivative identity (obtained at the
physical alphabet from the paired inverse identity), integrality, a coefficient equal to one, and
nonnegativity of the coefficients.  The rank identity then follows from the determinant identity
alone, by the Euler identity `Σ_t h_t ∂_{h_t} det A_B = |B| det A_B`.
-/

open MvPolynomial

namespace SkewRestorationBash

/-- The determinant identity from the logarithmic-derivative identity, for generic polynomial
determinants with an integral coefficient equal to one. -/
theorem central_det_identity_of_log_derivs {σ : Type*} [DecidableEq σ]
    (P Q D : MvPolynomial σ ℚ) (hPQ : P * Q ≠ 0) (hD : D * D ≠ 0)
    (hlog : ∀ t, (P * Q) * pderiv t (D * D) = (D * D) * pderiv t (P * Q))
    (hint : ∀ m, ∃ z : ℤ, (P * Q).coeff m = z) (hintD : ∀ m, ∃ z : ℤ, (D * D).coeff m = z)
    (hone : ∃ m, (P * Q).coeff m = 1) (honeD : ∃ m, (D * D).coeff m = 1)
    (hnn : ∀ m, 0 ≤ (P * Q).coeff m) : P * Q = D * D := by
  obtain ⟨c, hc⟩ := proportional_of_pderiv_log_eq (P * Q) (D * D) hPQ hD hlog
  have h1 := proportional_const_eq_one (P * Q) (D * D) c hc hint hintD hone honeD hnn
  rw [hc, h1, C_1, one_mul]

/-- The determinant identity with the sign fixed by positivity at a rational point, and unit
(`±1`) coefficients: the form that applies to Jacobi–Trudi determinants, whose coefficients in the
raws are not all nonnegative. -/
theorem central_det_identity_of_log_derivs_pos {σ : Type*} [DecidableEq σ]
    (P Q D : MvPolynomial σ ℚ) (hPQ : P * Q ≠ 0) (hD : D * D ≠ 0)
    (hlog : ∀ t, (P * Q) * pderiv t (D * D) = (D * D) * pderiv t (P * Q))
    (hint : ∀ m, ∃ z : ℤ, (P * Q).coeff m = z) (hintD : ∀ m, ∃ z : ℤ, (D * D).coeff m = z)
    (hone : ∃ m, (P * Q).coeff m = 1 ∨ (P * Q).coeff m = -1)
    (honeD : ∃ m, (D * D).coeff m = 1 ∨ (D * D).coeff m = -1)
    (a : σ → ℚ) (hPa : 0 < MvPolynomial.eval a (P * Q))
    (hDa : 0 < MvPolynomial.eval a (D * D)) : P * Q = D * D := by
  obtain ⟨c, hc⟩ := proportional_of_pderiv_log_eq (P * Q) (D * D) hPQ hD hlog
  have h1 := proportional_const_eq_one_of_pos (P * Q) (D * D) c hc hint hintD hone honeD a hPa hDa
  rw [hc, h1, C_1, one_mul]

/-- The Euler operator `Σ_{t ∈ T} h_t ∂_{h_t}` on polynomials in the raws. -/
noncomputable def eulerOp (T : Finset ℤ) (f : MvPolynomial ℤ ℚ) : MvPolynomial ℤ ℚ :=
  ∑ t ∈ T, X t * pderiv t f

theorem eulerOp_mul (T : Finset ℤ) (f g : MvPolynomial ℤ ℚ) :
    eulerOp T (f * g) = eulerOp T f * g + f * eulerOp T g := by
  unfold eulerOp
  simp only [pderiv_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro t _; ring
  · apply Finset.sum_congr rfl; intro t _; ring

/-- The rank identity from the determinant identity: boards of sizes `a`, `b`, `d` with
`det B_a · det B_b = (det B_d)²` satisfy `a + b = 2 d`. -/
theorem central_rank_identity {a b d : ℕ} (ra ca : Fin a → ℤ) (rb cb : Fin b → ℤ)
    (rd cd : Fin d → ℤ) (T : Finset ℤ) (hTa : ∀ i j, ra i - ca j ∈ T)
    (hTb : ∀ i j, rb i - cb j ∈ T) (hTd : ∀ i j, rd i - cd j ∈ T)
    (hdet : (genBoard ra ca).det * (genBoard rb cb).det = (genBoard rd cd).det * (genBoard rd cd).det)
    (hne : (genBoard ra ca).det * (genBoard rb cb).det ≠ 0) : a + b = 2 * d := by
  have ea : eulerOp T (genBoard ra ca).det = (a : MvPolynomial ℤ ℚ) * (genBoard ra ca).det :=
    sum_X_mul_pderiv_det_genBoard ra ca T hTa
  have eb : eulerOp T (genBoard rb cb).det = (b : MvPolynomial ℤ ℚ) * (genBoard rb cb).det :=
    sum_X_mul_pderiv_det_genBoard rb cb T hTb
  have ed : eulerOp T (genBoard rd cd).det = (d : MvPolynomial ℤ ℚ) * (genBoard rd cd).det :=
    sum_X_mul_pderiv_det_genBoard rd cd T hTd
  have h := congrArg (eulerOp T) hdet
  rw [eulerOp_mul, eulerOp_mul, ea, eb, ed] at h
  have h2 : (((a + b : ℕ) : MvPolynomial ℤ ℚ) - ((2 * d : ℕ) : MvPolynomial ℤ ℚ)) *
      ((genBoard ra ca).det * (genBoard rb cb).det) = 0 := by
    push_cast
    linear_combination h - (2 * (d : MvPolynomial ℤ ℚ)) * hdet
  rcases mul_eq_zero.mp h2 with h3 | h3
  · have h4 : (((a + b : ℕ) : MvPolynomial ℤ ℚ)) = ((2 * d : ℕ) : MvPolynomial ℤ ℚ) := sub_eq_zero.mp h3
    exact_mod_cast h4
  · exact absurd h3 hne
