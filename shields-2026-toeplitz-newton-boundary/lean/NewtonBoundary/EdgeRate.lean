/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.EdgeExistence

/-!
# `eq:mobius-edge-expansion`: the rate `τ_± = ±r^{-1}(1 + O(E^{1/2}))`

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 (`sec:mobius-opening`), the rate half
of `eq:mobius-edge-expansion` in `lem:mobius-quadratic-packet`, which `EdgeExistence` left at
"one critical point in each disc of any radius below `2`".

The rate needs nothing new: **run the same Rouché count on a disc whose radius is the error
itself.**  On the circle `‖s - 1‖ = η` the model's eliminated equation satisfies
`‖2(s²-1)‖ = 2η‖s+1‖ ≥ 2η(2-η)`, which for `η ≤ 1` is at least `2η` and so strictly exceeds a
perturbation of size `η`.  Rouché therefore puts the critical point inside that disc, and
`‖s - 1‖ < η` is the rate.

Two further steps make the input available.

* **The `j = 1` clauses of `eq:mobius-raw-normal-form` are elementary.**  `H_p` is affine in `p`
  and `p = p₀ + 2ry` is affine in `y`, so both the pencil and the model `1 - 2ys + s²` are
  affine in `y`; the `y`-derivative of their difference is then the difference of its values at
  two `y`'s and a sup bound gives it outright, with the factor `2` and no Cauchy estimate.
* **The `𝔊`-level hypothesis is a product bound.**  `𝔊 = F₀D₁ - D₀F₁` is bilinear in the four
  `y`-coefficients, so `norm_criticalPoly_sub_model_le` turns bounds on those four into a bound
  on `𝔊 - 2(s²-1)`, which is what `EdgeExistence` consumes.

## Main results

* `norm_affine_deriv_le` — the `j = 1` clause from affineness alone.
* `norm_criticalPoly_sub_model_le` — the bridge from the four coefficient bounds to `𝔊`.
* `norm_model_ge_of_mem_sphere_pos`, `…_neg` — the model's lower bound on the small circle.
* `exists_critical_pos_rate`, `exists_critical_neg_rate` — **the rate**, `‖s ∓ 1‖ < η`.
* `norm_tau_sub_inv_lt` — the same in the paper's variable: `‖τ_± ∓ r^{-1}‖ < η/r`, which is
  `τ_± = ±r^{-1}(1 + O(η))`.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Metric

/-! ### The `y`-derivative clause, from affineness -/

/-- **The `j = 1` clauses of `eq:mobius-raw-normal-form`.**  An affine function of `y` has
`∂_y f = f(1) - f(0)`, so the `y`-derivative of the difference of two affine families is the
difference of its values at `y = 0` and `y = 1`.  No Cauchy estimate and no differentiation
under an integral: the pencil is affine in `p`, hence in `y`, and so is the model. -/
theorem norm_affine_deriv_le {f₀ f₁ g₀ g₁ : ℂ} {η : ℝ}
    (h0 : ‖f₀ - g₀‖ ≤ η) (h1 : ‖f₁ - g₁‖ ≤ η) :
    ‖(f₁ - f₀) - (g₁ - g₀)‖ ≤ 2 * η := by
  have hrw : (f₁ - f₀) - (g₁ - g₀) = (f₁ - g₁) - (f₀ - g₀) := by ring
  rw [hrw]
  calc ‖(f₁ - g₁) - (f₀ - g₀)‖ ≤ ‖f₁ - g₁‖ + ‖f₀ - g₀‖ := norm_sub_le _ _
    _ ≤ η + η := add_le_add h1 h0
    _ = 2 * η := by ring

/-! ### From the four coefficient bounds to the eliminated equation -/

/-- **The bridge.**  The model `1 - 2ys + s²` has `y`-coefficients `F₀ = 1+s²`, `F₁ = -2s`,
`D₀ = 2s`, `D₁ = -2`, and `𝔊 = F₀D₁ - D₀F₁ = 2(s²-1)`.  Since `𝔊` is bilinear in them, bounds
on the four differences give a bound on `𝔊 - 2(s²-1)`, on any disc where `‖s‖ ≤ 2`. -/
theorem norm_criticalPoly_sub_model_le {F₀ F₁ D₀ D₁ : ℂ → ℂ} {a b c d : ℝ} {s : ℂ}
    (hs : ‖s‖ ≤ 2) (ha : ‖F₀ s - (1 + s ^ 2)‖ ≤ a) (hb : ‖F₁ s - (-2 * s)‖ ≤ b)
    (hc : ‖D₀ s - 2 * s‖ ≤ c) (hd : ‖D₁ s - (-2)‖ ≤ d) (_hbn : 0 ≤ b) (_hdn : 0 ≤ d) :
    ‖criticalPoly F₀ F₁ D₀ D₁ s - 2 * (s ^ 2 - 1)‖
      ≤ a * (2 + d) + 5 * d + (c * (4 + b) + 4 * b) := by
  have hs2 : ‖(1 : ℂ) + s ^ 2‖ ≤ 5 := by
    have : ‖s ^ 2‖ ≤ 4 := by
      rw [norm_pow]
      nlinarith [norm_nonneg s]
    calc ‖(1 : ℂ) + s ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖s ^ 2‖ := norm_add_le _ _
      _ ≤ 1 + 4 := by simpa using this
      _ = 5 := by norm_num
  have h2s : ‖(2 : ℂ) * s‖ ≤ 4 := by
    rw [norm_mul]
    simpa using by nlinarith [norm_nonneg s, hs, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hD₁ : ‖D₁ s‖ ≤ 2 + d := by
    have hx : ‖(D₁ s - (-2)) + (-2 : ℂ)‖ ≤ ‖D₁ s - (-2)‖ + ‖(-2 : ℂ)‖ := norm_add_le _ _
    have he : (D₁ s - (-2)) + (-2 : ℂ) = D₁ s := by ring
    have hn2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
    rw [he, hn2] at hx
    linarith
  have hF₁ : ‖F₁ s‖ ≤ 4 + b := by
    have hx : ‖(F₁ s - (-2 * s)) + (-2 : ℂ) * s‖ ≤ ‖F₁ s - (-2 * s)‖ + ‖(-2 : ℂ) * s‖ :=
      norm_add_le _ _
    have he : (F₁ s - (-2 * s)) + (-2 : ℂ) * s = F₁ s := by ring
    have hn2 : ‖(-2 : ℂ) * s‖ = 2 * ‖s‖ := by
      rw [norm_mul]
      norm_num
    rw [he, hn2] at hx
    nlinarith [norm_nonneg s]
  -- the two bilinear comparisons
  have hprod1 : ‖F₀ s * D₁ s - (1 + s ^ 2) * (-2)‖ ≤ a * (2 + d) + 5 * d := by
    have hrw : F₀ s * D₁ s - (1 + s ^ 2) * (-2)
        = (F₀ s - (1 + s ^ 2)) * D₁ s + (1 + s ^ 2) * (D₁ s - (-2)) := by ring
    rw [hrw]
    calc ‖(F₀ s - (1 + s ^ 2)) * D₁ s + (1 + s ^ 2) * (D₁ s - (-2))‖
        ≤ ‖(F₀ s - (1 + s ^ 2)) * D₁ s‖ + ‖(1 + s ^ 2) * (D₁ s - (-2))‖ := norm_add_le _ _
      _ = ‖F₀ s - (1 + s ^ 2)‖ * ‖D₁ s‖ + ‖1 + s ^ 2‖ * ‖D₁ s - (-2)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ a * (2 + d) + 5 * d := by
          have h1 : ‖F₀ s - (1 + s ^ 2)‖ * ‖D₁ s‖ ≤ a * (2 + d) :=
            mul_le_mul ha hD₁ (norm_nonneg _) (le_trans (norm_nonneg _) ha)
          have h2 : ‖1 + s ^ 2‖ * ‖D₁ s - (-2)‖ ≤ 5 * d :=
            mul_le_mul hs2 hd (norm_nonneg _) (by norm_num)
          linarith
  have hprod2 : ‖D₀ s * F₁ s - 2 * s * (-2 * s)‖ ≤ c * (4 + b) + 4 * b := by
    have hrw : D₀ s * F₁ s - 2 * s * (-2 * s)
        = (D₀ s - 2 * s) * F₁ s + 2 * s * (F₁ s - (-2 * s)) := by ring
    rw [hrw]
    calc ‖(D₀ s - 2 * s) * F₁ s + 2 * s * (F₁ s - (-2 * s))‖
        ≤ ‖(D₀ s - 2 * s) * F₁ s‖ + ‖2 * s * (F₁ s - (-2 * s))‖ := norm_add_le _ _
      _ = ‖D₀ s - 2 * s‖ * ‖F₁ s‖ + ‖2 * s‖ * ‖F₁ s - (-2 * s)‖ := by rw [norm_mul, norm_mul]
      _ ≤ c * (4 + b) + 4 * b := by
          have h1 : ‖D₀ s - 2 * s‖ * ‖F₁ s‖ ≤ c * (4 + b) :=
            mul_le_mul hc hF₁ (norm_nonneg _) (le_trans (norm_nonneg _) hc)
          have h2 : ‖2 * s‖ * ‖F₁ s - (-2 * s)‖ ≤ 4 * b :=
            mul_le_mul h2s hb (norm_nonneg _) (by norm_num)
          linarith
  have hmodel : criticalPoly F₀ F₁ D₀ D₁ s - 2 * (s ^ 2 - 1)
      = (F₀ s * D₁ s - (1 + s ^ 2) * (-2)) - (D₀ s * F₁ s - 2 * s * (-2 * s)) := by
    rw [criticalPoly]
    ring
  rw [hmodel]
  calc ‖(F₀ s * D₁ s - (1 + s ^ 2) * (-2)) - (D₀ s * F₁ s - 2 * s * (-2 * s))‖
      ≤ ‖F₀ s * D₁ s - (1 + s ^ 2) * (-2)‖ + ‖D₀ s * F₁ s - 2 * s * (-2 * s)‖ :=
        norm_sub_le _ _
    _ ≤ a * (2 + d) + 5 * d + (c * (4 + b) + 4 * b) := add_le_add hprod1 hprod2

/-! ### The model's lower bound on a small circle -/

/-- On `‖s - 1‖ = η` the model's eliminated equation has `‖2(s²-1)‖ ≥ 2η(2-η)`: the factor
`s - 1` contributes `η` exactly and `s + 1 = (s-1) + 2` is at least `2 - η`. -/
theorem norm_model_ge_of_mem_sphere_pos {η : ℝ} (hη : 0 < η) {s : ℂ}
    (hs : s ∈ sphere (1 : ℂ) η) : 2 * η * (2 - η) ≤ ‖2 * (s ^ 2 - 1)‖ := by
  have hnorm : ‖s - 1‖ = η := by
    rw [mem_sphere, dist_eq_norm] at hs
    exact hs
  have hplus : 2 - η ≤ ‖s + 1‖ := by
    have hb : ‖(s + 1) - (s - 1)‖ ≤ ‖s + 1‖ + ‖s - 1‖ := norm_sub_le _ _
    have he : (s + 1) - (s - 1) = (2 : ℂ) := by ring
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [he, hn2, hnorm] at hb
    linarith
  have hfac : (2 : ℂ) * (s ^ 2 - 1) = 2 * ((s - 1) * (s + 1)) := by ring
  rw [hfac, norm_mul, norm_mul, hnorm]
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hn2]
  nlinarith [norm_nonneg (s + 1), hplus, hη.le]

/-- The same about `-1`. -/
theorem norm_model_ge_of_mem_sphere_neg {η : ℝ} (hη : 0 < η) {s : ℂ}
    (hs : s ∈ sphere (-1 : ℂ) η) : 2 * η * (2 - η) ≤ ‖2 * (s ^ 2 - 1)‖ := by
  have hnorm : ‖s + 1‖ = η := by
    rw [mem_sphere, dist_eq_norm] at hs
    have hrw : s - -1 = s + 1 := by ring
    rwa [hrw] at hs
  have hminus : 2 - η ≤ ‖s - 1‖ := by
    have hb : ‖(s + 1) - (s - 1)‖ ≤ ‖s + 1‖ + ‖s - 1‖ := norm_sub_le _ _
    have he : (s + 1) - (s - 1) = (2 : ℂ) := by ring
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [he, hn2, hnorm] at hb
    linarith
  have hfac : (2 : ℂ) * (s ^ 2 - 1) = 2 * ((s + 1) * (s - 1)) := by ring
  rw [hfac, norm_mul, norm_mul, hnorm]
  have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  rw [hn2]
  nlinarith [norm_nonneg (s - 1), hminus, hη.le]

/-! ### The rate -/

/-- **`eq:mobius-edge-expansion`, the rate at the upper endpoint.**  A perturbation of the
model's eliminated equation bounded by `η` on the circle of radius `η` about `1` has its
critical point strictly inside that circle, so `‖s - 1‖ < η`.  With `η = O(E^{1/2})` this is
`s_+ = 1 + O(E^{1/2})`.

The same Rouché step as `EdgeExistence.exists_critical_pos`, run at the radius the error itself
sets rather than at a fixed one. -/
theorem exists_critical_pos_rate {F₀ F₁ D₀ D₁ : ℂ → ℂ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hG : AnalyticOnNhd ℂ (criticalPoly F₀ F₁ D₀ D₁) (closedBall 1 η))
    (hD : ∀ s ∈ ball (1 : ℂ) η, D₁ s ≠ 0)
    (hbound : ∀ s ∈ sphere (1 : ℂ) η,
      ‖criticalPoly F₀ F₁ D₀ D₁ s - 2 * (s ^ 2 - 1)‖ ≤ η) :
    ∃ s ∈ ball (1 : ℂ) η, ∃ y : ℂ, F₀ s + y * F₁ s = 0 ∧ D₀ s + y * D₁ s = 0 := by
  refine exists_critical_pos hη (by linarith) hG hD fun s hs => ?_
  have hlow := norm_model_ge_of_mem_sphere_pos hη hs
  have hup := hbound s hs
  nlinarith [hη, hη1]

/-- **`eq:mobius-edge-expansion`, the rate at the lower endpoint.** -/
theorem exists_critical_neg_rate {F₀ F₁ D₀ D₁ : ℂ → ℂ} {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hG : AnalyticOnNhd ℂ (criticalPoly F₀ F₁ D₀ D₁) (closedBall (-1) η))
    (hD : ∀ s ∈ ball (-1 : ℂ) η, D₁ s ≠ 0)
    (hbound : ∀ s ∈ sphere (-1 : ℂ) η,
      ‖criticalPoly F₀ F₁ D₀ D₁ s - 2 * (s ^ 2 - 1)‖ ≤ η) :
    ∃ s ∈ ball (-1 : ℂ) η, ∃ y : ℂ, F₀ s + y * F₁ s = 0 ∧ D₀ s + y * D₁ s = 0 := by
  refine exists_critical_neg hη (by linarith) hG hD fun s hs => ?_
  have hlow := norm_model_ge_of_mem_sphere_neg hη hs
  have hup := hbound s hs
  nlinarith [hη, hη1]

/-- **`eq:mobius-edge-expansion` in the paper's variable.**  The critical point of the scaled
pencil is `s = rτ`, so a localization `‖s ∓ 1‖ < η` is `‖τ ∓ r^{-1}‖ < η/r`, which is
`τ_± = ±r^{-1}(1 + O(η))`. -/
theorem norm_tau_sub_inv_lt {r η : ℝ} (hr : 0 < r) {s c : ℂ} (h : ‖s - c‖ < η) :
    ‖s / (r : ℂ) - c / (r : ℂ)‖ < η / r := by
  have hrne : ((r : ℂ)) ≠ 0 := by
    simp only [ne_eq, Complex.ofReal_eq_zero]
    exact hr.ne'
  have hrw : s / (r : ℂ) - c / (r : ℂ) = (s - c) / (r : ℂ) := by
    field_simp
  rw [hrw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  gcongr

end NewtonBoundary
