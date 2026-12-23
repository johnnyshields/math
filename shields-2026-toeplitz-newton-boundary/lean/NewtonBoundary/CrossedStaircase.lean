/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.ChebyshevUnfolding
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# `eq:Cheb-Q`: `Q_{n,ε}` is the pencil's rank-one staircase polynomial

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 (`sec:mobius-opening`),
`thm:chebyshev-unfolding`, the identification `ChebyshevUnfolding` left open.

`Mobius.chebQ` is *defined* as the right-hand side of `eq:Cheb-Q`,
`(h_ε/2)^{n-1}U_{n-1}((p-m_ε)/h_ε)`, and `ChebyshevUnfolding` pins it to the coefficient of the
Chebyshev generating function.  What was missing is that this is the **staircase polynomial** of
the crossed pencil in the normalization `thm:first-staircase` fixes, `Q_n = B_n(p)/(pd_1^n)`.
That is proved here, formally, with no convergence hypothesis: `|x| ≤ 1` is not needed, so the
identity holds as an identity of polynomials in `p` rather than only on the band.

## The computation

The pencil is `H_{ε,p} = (1-p)C_ε + pA_ε` with `A_ε(t) = (1-αt)(1-εβt)` the numerator of
`eq:crossed-unfolding` and `C_ε(t) = (1+βt)(1+εαt)` its denominator, in the sign convention
`Symbol` carries.  `pencil_denominator_eq_chebyshev` makes `H_{ε,p}` the Chebyshev denominator
`1 - 2xrt + r²t²`, and `chebSeries_mul_pencil` inverts it: the three-term recurrence is exactly
the vanishing of the coefficients of the product past degree one.  Multiplying by `C_ε` and
using `U_n + U_{n-2} = 2xU_{n-1}` collapses three terms to one,
\[ [t^n]\frac{C_\eps}{H_{\eps,p}} = r^{n-1}U_{n-1}(x)\bigl(2xr+\beta+\eps\alpha\bigr), \]
and `2xr + β + εα = (α+β)(1+ε)p` is `pencil_denominator_eq_chebyshev`'s own linear identity.
Since `d_1 = [z^1]D_ε = (α+β)(1+ε)`, dividing by `pd_1^n` leaves `eq:Cheb-Q` exactly.

## Main results

* `crossedPencil_eq` — the pencil is `(1-p)C_ε + pA_ε`, and `crossedNumer_eq_mul`,
  `crossedDenom_eq_mul` are the two factorizations, so the objects are the ones
  `eq:crossed-unfolding` names.
* `chebSeries_mul_pencil` — the Chebyshev series inverts the pencil.
* `staircase_coeff_eq` — `[t^n](C_ε/H_{ε,p}) = p\,d_1^n\,Q_{n,ε}(p)`, which is `eq:Cheb-Q`.
* `d_one_eq` — `d_1 = (α+β)(1+ε)` is the first Taylor coefficient of `D_ε`.

Sorry-free.
-/

namespace NewtonBoundary

open PowerSeries Polynomial.Chebyshev

/-! ## The three series of `eq:crossed-unfolding` -/

/-- `C_ε(t) = (1+βt)(1+εαt)`, the denominator factor of `eq:crossed-unfolding` in the sign
convention of `Symbol`, as a formal series. -/
noncomputable def crossedNumer (α β ε : ℝ) : PowerSeries ℝ :=
  1 + C (β + ε * α) * X + C (ε * α * β) * X ^ 2

/-- `A_ε(t) = (1-αt)(1-εβt)`, the numerator factor of `eq:crossed-unfolding`. -/
noncomputable def crossedDenom (α β ε : ℝ) : PowerSeries ℝ :=
  1 - C (α + ε * β) * X + C (ε * α * β) * X ^ 2

/-- The pencil denominator `H_{ε,p}(t) = 1 + [β+εα-(α+β)(1+ε)p]t + εαβt²` of
`thm:chebyshev-unfolding`. -/
noncomputable def crossedPencil (α β ε p : ℝ) : PowerSeries ℝ :=
  1 + C (β + ε * α - (α + β) * (1 + ε) * p) * X + C (ε * α * β) * X ^ 2

theorem crossedNumer_eq_mul (α β ε : ℝ) :
    crossedNumer α β ε = (1 + C β * X) * (1 + C (ε * α) * X) := by
  have f1 : (C β : PowerSeries ℝ) + C (ε * α) = C (β + ε * α) := (map_add _ _ _).symm
  have f2 : (C β : PowerSeries ℝ) * C (ε * α) = C (ε * α * β) := by
    rw [← map_mul]
    congr 1
    ring
  rw [crossedNumer]
  linear_combination (-X : PowerSeries ℝ) * f1 - (X : PowerSeries ℝ) ^ 2 * f2

theorem crossedDenom_eq_mul (α β ε : ℝ) :
    crossedDenom α β ε = (1 - C α * X) * (1 - C (ε * β) * X) := by
  have f1 : (C α : PowerSeries ℝ) + C (ε * β) = C (α + ε * β) := (map_add _ _ _).symm
  have f2 : (C α : PowerSeries ℝ) * C (ε * β) = C (ε * α * β) := by
    rw [← map_mul]
    congr 1
    ring
  rw [crossedDenom]
  linear_combination (X : PowerSeries ℝ) * f1 - (X : PowerSeries ℝ) ^ 2 * f2

/-- **The pencil is what its name says.**  `H_{ε,p} = (1-p)C_ε + pA_ε`: the crossed symbol's
denominator weighted by `1-p` and its numerator by `p`, which is the rank-one pencil of
`eq:SE-symbol`. -/
theorem crossedPencil_eq (α β ε p : ℝ) :
    crossedPencil α β ε p
      = C (1 - p) * crossedNumer α β ε + C p * crossedDenom α β ε := by
  have e1 : (C (1 - p) : PowerSeries ℝ) + C p = 1 := by
    rw [← map_add]
    norm_num
  have e2 : (C (1 - p) : PowerSeries ℝ) * C (β + ε * α) - C p * C (α + ε * β)
      = C (β + ε * α - (α + β) * (1 + ε) * p) := by
    rw [← map_mul, ← map_mul, ← map_sub]
    congr 1
    ring
  have e3 : (C (1 - p) : PowerSeries ℝ) * C (ε * α * β) + C p * C (ε * α * β)
      = C (ε * α * β) := by
    rw [← map_mul, ← map_mul, ← map_add]
    congr 1
    ring
  rw [crossedPencil, crossedNumer, crossedDenom]
  linear_combination (-1 : PowerSeries ℝ) * e1 - (X : PowerSeries ℝ) * e2
    - (X : PowerSeries ℝ) ^ 2 * e3

/-- `d_1 = (α+β)(1+ε)`, the first Taylor coefficient of `D_ε` of `eq:crossed-unfolding`: the
normalization `thm:first-staircase` divides by. -/
theorem d_one_eq (α β ε : ℝ) :
    (α + ε * β) + (β + ε * α) = (α + β) * (1 + ε) := by ring

/-! ## The Chebyshev series inverts the pencil -/

/-- The Chebyshev generating series `∑_n r^nU_n(x)t^n` as a formal series.  No convergence is
asserted or needed: everything below is an identity of coefficients. -/
noncomputable def chebSeries (x r : ℝ) : PowerSeries ℝ := PowerSeries.mk fun n => r ^ n * uEval x n

/-- The coefficients of a quadratic series times an arbitrary one, past degree one. -/
private theorem coeff_quadratic_mul (a b : ℝ) (S : PowerSeries ℝ) (n : ℕ) :
    coeff (n + 2) ((1 + C a * X + C b * X ^ 2) * S)
      = coeff (n + 2) S + a * coeff (n + 1) S + b * coeff n S := by
  have hX2 : (C b * X ^ 2 : PowerSeries ℝ) * S = C b * (X * (X * S)) := by
    rw [pow_two]
    ring
  have hX1 : (C a * X : PowerSeries ℝ) * S = C a * (X * S) := by ring
  rw [add_mul, add_mul, one_mul, hX1, hX2, map_add, map_add, coeff_C_mul, coeff_C_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, coeff_succ_X_mul]

private theorem coeff_quadratic_mul_one (a b : ℝ) (S : PowerSeries ℝ) :
    coeff 1 ((1 + C a * X + C b * X ^ 2) * S) = coeff 1 S + a * coeff 0 S := by
  have hX2 : (C b * X ^ 2 : PowerSeries ℝ) * S = C b * (X * (X * S)) := by
    rw [pow_two]
    ring
  have hX1 : (C a * X : PowerSeries ℝ) * S = C a * (X * S) := by ring
  have hb : coeff 0 ((X : PowerSeries ℝ) * S) = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
  rw [add_mul, add_mul, one_mul, hX1, hX2, map_add, map_add, coeff_C_mul, coeff_C_mul,
    coeff_succ_X_mul, coeff_succ_X_mul, hb, mul_zero, add_zero]

@[simp] theorem coeff_chebSeries (x r : ℝ) (n : ℕ) :
    coeff n (chebSeries x r) = r ^ n * uEval x n := by
  rw [chebSeries, coeff_mk]

/-- **The Chebyshev series inverts the pencil.**  `(1 - 2xrt + r²t²)∑_nr^nU_n(x)t^n = 1`, as
formal series: the three-term recurrence `U_{n+2} = 2xU_{n+1} - U_n` is exactly the vanishing of
the product's coefficients past degree one. -/
theorem chebSeries_mul_pencil (x r : ℝ) :
    (1 + C (-(2 * x * r)) * X + C (r ^ 2) * X ^ 2) * chebSeries x r = 1 := by
  ext n
  match n with
  | 0 =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    simp [chebSeries]
  | 1 =>
    rw [coeff_quadratic_mul_one, coeff_chebSeries, coeff_chebSeries, coeff_one]
    simp only [uEval_one, uEval_zero, pow_one, pow_zero]
    ring_nf
    simp
  | (n + 2) =>
    rw [coeff_quadratic_mul, coeff_chebSeries, coeff_chebSeries, coeff_chebSeries, coeff_one]
    rw [uEval_add_two, ite_eq_right (by omega)]
    ring

/-! ## `eq:Cheb-Q` -/

/-- **`eq:Cheb-Q`.**  The rank-one staircase coefficient of the crossed pencil, in the
normalization `thm:first-staircase` fixes, is `Q_{n,ε}`:
`[t^n](C_ε/H_{ε,p}) = p\,d_1^n\,Q_{n,ε}(p)` with `d_1 = (α+β)(1+ε)`.

The identity is formal, so it holds for every real `p` and not only on the band. -/
theorem staircase_coeff_eq {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    coeff n (crossedNumer α β ε
        * chebSeries ((p - mEps α β ε) / hEps α β ε) (Real.sqrt (ε * α * β)))
      = p * ((α + β) * (1 + ε)) ^ n *
          ((hEps α β ε / 2) ^ (n - 1) *
            (U ℝ ((n : ℤ) - 1)).eval ((p - mEps α β ε) / hEps α β ε)) := by
  set x : ℝ := (p - mEps α β ε) / hEps α β ε with hx
  set r : ℝ := Real.sqrt (ε * α * β) with hrdef
  have hεαβ : (0 : ℝ) < ε * α * β := by positivity
  have hr2 : r ^ 2 = ε * α * β := Real.sq_sqrt hεαβ.le
  have hDne : ((α + β) * (1 + ε)) ≠ 0 := by positivity
  -- the linear identity of `pencil_denominator_eq_chebyshev`
  have hx2r : 2 * x * r + (β + ε * α) = (α + β) * (1 + ε) * p := by
    have hbase : 2 * ((p - mEps α β ε) / hEps α β ε) * Real.sqrt (ε * α * β)
        = (α + β) * (1 + ε) * p - (β + ε * α) := by
      rw [mEps, hEps]
      field_simp
    rw [hx, hrdef, hbase]
    ring
  -- `chebQ` against the generating coefficient, at every index
  have hQ : ∀ m : ℕ, ((α + β) * (1 + ε)) ^ m * ((hEps α β ε / 2) ^ m * uEval x m)
      = r ^ m * uEval x m := by
    intro m
    have hh2 : hEps α β ε / 2 = r / ((α + β) * (1 + ε)) := by
      rw [hEps, hrdef]
      ring
    rw [hh2, ← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  match n, hn with
  | 1, _ =>
    rw [crossedNumer, coeff_quadratic_mul_one, coeff_chebSeries, coeff_chebSeries]
    have h1 : (U ℝ (((1 : ℕ) : ℤ) - 1)).eval x = 1 := by
      norm_num [U_zero]
    simp only [uEval_one, uEval_zero, pow_one, pow_zero, Nat.sub_self, h1, mul_one]
    linear_combination hx2r
  | (m + 2), _ =>
    rw [crossedNumer, coeff_quadratic_mul, coeff_chebSeries, coeff_chebSeries, coeff_chebSeries]
    have hidx : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hsub : (m + 2) - 1 = m + 1 := by omega
    rw [hidx, hsub]
    have hU : (U ℝ ((m + 1 : ℕ) : ℤ)).eval x = uEval x (m + 1) := rfl
    rw [hU]
    have hlhs : r ^ (m + 2) * uEval x (m + 2)
          + (β + ε * α) * (r ^ (m + 1) * uEval x (m + 1))
          + ε * α * β * (r ^ m * uEval x m)
        = r ^ (m + 1) * uEval x (m + 1) * (2 * x * r + (β + ε * α)) := by
      rw [uEval_add_two, ← hr2]
      ring
    have hrhs : p * ((α + β) * (1 + ε)) ^ (m + 2)
          * ((hEps α β ε / 2) ^ (m + 1) * uEval x (m + 1))
        = p * ((α + β) * (1 + ε)) * (((α + β) * (1 + ε)) ^ (m + 1) *
            ((hEps α β ε / 2) ^ (m + 1) * uEval x (m + 1))) := by ring
    rw [hlhs, hx2r, hrhs, hQ (m + 1)]
    ring

/-- `eq:Cheb-Q` in the paper's own notation: the staircase coefficient divided by `p d_1^n` is
`Mobius.chebQ`. -/
theorem chebQ_eq_staircase {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : p ≠ 0) :
    chebQ α β ε n p
      = coeff n (crossedNumer α β ε
          * chebSeries ((p - mEps α β ε) / hEps α β ε) (Real.sqrt (ε * α * β)))
        / (p * ((α + β) * (1 + ε)) ^ n) := by
  have hDne : ((α + β) * (1 + ε)) ≠ 0 := by positivity
  rw [staircase_coeff_eq hα hβ hε hn p, chebQ]
  field_simp

end NewtonBoundary
