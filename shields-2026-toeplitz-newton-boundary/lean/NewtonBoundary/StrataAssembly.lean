/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.AdaptedOrders
import NewtonBoundary.Strata

/-!
# `cor:Newton-strata`: the finite part and the tail, composed

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
step of `prop:app-Newton-completeness` that `Completeness` left in two halves — and with it the
closing sentence of `cor:Newton-strata`.

`Completeness` proves the finite part (the degreewise regrouping) and the tail (the uniform
Cauchy estimate) separately.  The proposition needs them **together**, and joining them is not
quite mechanical: the finite part must be taken over `j ≤ J` with `J` past the normalization
`ν`, where the natural-subtraction form `n^{ν-j}` used inside `Completeness` is wrong.  Writing
the normalization as `n^ν b_j/n^j` fixes that and makes the indices above `ν` behave, which is
exactly the regime in which the tail estimate `O(n^{ν-J-1})` is small.

## Main results

* `norm_scaled_finite_sub_le` — the finite part with the normalization in the form that survives
  `j > ν`.
* `tendsto_scaled_series` — **the composition**: with the coefficients converging up to `J` and
  Cauchy's estimate past it, the normalized analytic family converges to the adapted polynomial
  on `‖z‖ ≤ M`.  This is `eq:appNF-adapted-limits` for the numerator `eq:appNF-B`, tail included.

Sorry-free.
-/

open Filter Topology

namespace NewtonBoundary

/-! ## The finite part -/

/-- The finite part of `eq:appNF-adapted-limits` with the normalization written as `n^νb_j/n^j`.
`Completeness.norm_scaled_poly_sub_le` writes it as `n^{ν-j}b_j`, which is only correct while
`j ≤ ν`; the form here is the one the tail estimate needs, where the sum runs past `ν`. -/
theorem norm_scaled_finite_sub_le {b β : ℕ → ℂ} {M : ℝ} {ν J n : ℕ} {z : ℂ}
    (hz : ‖z‖ ≤ M) (hn : 0 < n) :
    ‖((n : ℂ) ^ ν * ∑ j ∈ Finset.range (J + 1), b j * (z / (n : ℂ)) ^ j)
        - ∑ j ∈ Finset.range (J + 1), β j * z ^ j‖
      ≤ ∑ j ∈ Finset.range (J + 1), ‖(n : ℂ) ^ ν * b j / (n : ℂ) ^ j - β j‖ * M ^ j := by
  have hn0 : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hrw : ((n : ℂ) ^ ν * ∑ j ∈ Finset.range (J + 1), b j * (z / (n : ℂ)) ^ j)
      - ∑ j ∈ Finset.range (J + 1), β j * z ^ j
      = ∑ j ∈ Finset.range (J + 1), ((n : ℂ) ^ ν * b j / (n : ℂ) ^ j - β j) * z ^ j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [div_pow]
    field_simp
  rw [hrw]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz j) (norm_nonneg _)

/-- The finite part tends to zero when every one of its finitely many coefficients does. -/
theorem tendsto_scaled_finite {b : ℕ → ℕ → ℂ} {β : ℕ → ℂ} {M : ℝ} {ν J : ℕ}
    (hcoef : ∀ j ∈ Finset.range (J + 1),
      Tendsto (fun n : ℕ => (n : ℂ) ^ ν * b n j / (n : ℂ) ^ j) atTop (𝓝 (β j))) :
    Tendsto (fun n : ℕ => ∑ j ∈ Finset.range (J + 1),
        ‖(n : ℂ) ^ ν * b n j / (n : ℂ) ^ j - β j‖ * M ^ j) atTop (𝓝 0) := by
  have hzero : ∀ j ∈ Finset.range (J + 1),
      Tendsto (fun n : ℕ => ‖(n : ℂ) ^ ν * b n j / (n : ℂ) ^ j - β j‖ * M ^ j)
        atTop (𝓝 0) := by
    intro j hj
    have hsub : Tendsto (fun n : ℕ => (n : ℂ) ^ ν * b n j / (n : ℂ) ^ j - β j) atTop (𝓝 0) := by
      simpa using (hcoef j hj).sub_const (β j)
    have hnorm : Tendsto (fun n : ℕ => ‖(n : ℂ) ^ ν * b n j / (n : ℂ) ^ j - β j‖)
        atTop (𝓝 0) := by
      simpa using hsub.norm
    simpa using hnorm.mul_const (M ^ j)
  simpa using tendsto_finsetSum (Finset.range (J + 1)) hzero

/-! ## The tail -/

/-- The normalized tail is `O(n^{ν-J-1})`, which tends to zero once `J` is past `ν`. -/
theorem tendsto_scaled_tail_bound {C M R₀ : ℝ} {ν J : ℕ} (hν : ν < J + 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ ν * (2 * C * (M / R₀) ^ (J + 1)
      * (((n : ℝ)) ^ (J + 1))⁻¹)) atTop (𝓝 0) := by
  have hrw : ∀ n : ℕ, 0 < n → (n : ℝ) ^ ν * (2 * C * (M / R₀) ^ (J + 1)
      * (((n : ℝ)) ^ (J + 1))⁻¹)
      = (2 * C * (M / R₀) ^ (J + 1)) * (((n : ℝ)) ^ (J + 1 - ν))⁻¹ := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsplit : ((n : ℝ)) ^ (J + 1) = (n : ℝ) ^ ν * ((n : ℝ)) ^ (J + 1 - ν) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit]
    field_simp
  have hk : J + 1 - ν ≠ 0 := by omega
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ)) ^ (J + 1 - ν)) atTop atTop :=
    (tendsto_pow_atTop hk).comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun n : ℕ => (((n : ℝ)) ^ (J + 1 - ν))⁻¹) atTop (𝓝 0) :=
    h1.inv_tendsto_atTop
  have hfinal : Tendsto
      (fun n : ℕ => (2 * C * (M / R₀) ^ (J + 1)) * (((n : ℝ)) ^ (J + 1 - ν))⁻¹)
      atTop (𝓝 0) := by
    simpa using hpow.const_mul (2 * C * (M / R₀) ^ (J + 1))
  refine hfinal.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (hrw n hn).symm

/-! ## The composition -/

/-- **`eq:appNF-adapted-limits` for the analytic numerator, finite part and tail together.**
With the finitely many normalized coefficients converging up to a degree `J` past the
normalization `ν`, and Cauchy's estimate `‖b_j‖ ≤ CR₀^{-j}` past it, the normalized family
converges to the adapted polynomial uniformly on `‖z‖ ≤ M` — the constant in the tail bound
depends on `C`, `M`, `R₀`, `J` alone. -/
theorem tendsto_scaled_series {b : ℕ → ℕ → ℂ} {β : ℕ → ℂ} {M R₀ C : ℝ} {ν J : ℕ}
    (hν : ν < J + 1) (hC : 0 ≤ C) (hR₀ : 0 < R₀) (hM : 0 ≤ M)
    (hb : ∀ n j, ‖b n j‖ ≤ C / R₀ ^ j)
    (hcoef : ∀ j ∈ Finset.range (J + 1),
      Tendsto (fun n : ℕ => (n : ℂ) ^ ν * b n j / (n : ℂ) ^ j) atTop (𝓝 (β j)))
    {z : ℂ} (hz : ‖z‖ ≤ M)
    (hsum : ∀ n : ℕ, Summable fun j : ℕ => b n j * (z / (n : ℂ)) ^ j) :
    Tendsto (fun n : ℕ => ‖(n : ℂ) ^ ν * ∑' j : ℕ, b n j * (z / (n : ℂ)) ^ j
        - ∑ j ∈ Finset.range (J + 1), β j * z ^ j‖) atTop (𝓝 0) := by
  have hbig : Tendsto (fun n : ℕ => (n : ℝ) * R₀) atTop atTop :=
    Filter.Tendsto.atTop_mul_const hR₀ tendsto_natCast_atTop_atTop
  refine squeeze_zero' (g := fun n : ℕ =>
    (∑ j ∈ Finset.range (J + 1), ‖(n : ℂ) ^ ν * b n j / (n : ℂ) ^ j - β j‖ * M ^ j)
      + (n : ℝ) ^ ν * (2 * C * (M / R₀) ^ (J + 1) * (((n : ℝ)) ^ (J + 1))⁻¹)) ?_ ?_ ?_
  · filter_upwards with n using norm_nonneg _
  · filter_upwards [eventually_gt_atTop 0, hbig.eventually_ge_atTop (2 * M)] with n hn hn2
    have hn0 : ((n : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hsplit : ∑' j : ℕ, b n j * (z / (n : ℂ)) ^ j
        = (∑ j ∈ Finset.range (J + 1), b n j * (z / (n : ℂ)) ^ j)
          + ∑' j : ℕ, b n (j + (J + 1)) * (z / (n : ℂ)) ^ (j + (J + 1)) :=
      ((hsum n).sum_add_tsum_nat_add (J + 1)).symm
    have hrw : (n : ℂ) ^ ν * ∑' j : ℕ, b n j * (z / (n : ℂ)) ^ j
          - ∑ j ∈ Finset.range (J + 1), β j * z ^ j
        = (((n : ℂ) ^ ν * ∑ j ∈ Finset.range (J + 1), b n j * (z / (n : ℂ)) ^ j)
            - ∑ j ∈ Finset.range (J + 1), β j * z ^ j)
          + (n : ℂ) ^ ν * ∑' j : ℕ, b n (j + (J + 1)) * (z / (n : ℂ)) ^ (j + (J + 1)) := by
      rw [hsplit]
      ring
    rw [hrw]
    have htail := norm_scaled_tsum_tail_le (b := b n) (C := C) (R₀ := R₀) (M := M) (z := z)
      (n := n) J hC hR₀ hM (hb n) hz hn2 hn
    have hnorm : ‖((n : ℂ)) ^ ν‖ = (n : ℝ) ^ ν := by
      rw [norm_pow, Complex.norm_natCast]
    calc ‖(((n : ℂ) ^ ν * ∑ j ∈ Finset.range (J + 1), b n j * (z / (n : ℂ)) ^ j)
            - ∑ j ∈ Finset.range (J + 1), β j * z ^ j)
          + (n : ℂ) ^ ν * ∑' j : ℕ, b n (j + (J + 1)) * (z / (n : ℂ)) ^ (j + (J + 1))‖
        ≤ ‖((n : ℂ) ^ ν * ∑ j ∈ Finset.range (J + 1), b n j * (z / (n : ℂ)) ^ j)
              - ∑ j ∈ Finset.range (J + 1), β j * z ^ j‖
            + ‖(n : ℂ) ^ ν
              * ∑' j : ℕ, b n (j + (J + 1)) * (z / (n : ℂ)) ^ (j + (J + 1))‖ := norm_add_le _ _
      _ ≤ (∑ j ∈ Finset.range (J + 1), ‖(n : ℂ) ^ ν * b n j / (n : ℂ) ^ j - β j‖ * M ^ j)
            + (n : ℝ) ^ ν * (2 * C * (M / R₀) ^ (J + 1) * (((n : ℝ)) ^ (J + 1))⁻¹) := by
          refine add_le_add (norm_scaled_finite_sub_le hz hn) ?_
          rw [norm_mul, hnorm]
          exact mul_le_mul_of_nonneg_left htail (by positivity)
  · have h1 := tendsto_scaled_finite (b := b) (β := β) (M := M) (ν := ν) (J := J) hcoef
    have h2 := tendsto_scaled_tail_bound (C := C) (M := M) (R₀ := R₀) (ν := ν) (J := J) hν
    simpa using h1.add h2

end NewtonBoundary
