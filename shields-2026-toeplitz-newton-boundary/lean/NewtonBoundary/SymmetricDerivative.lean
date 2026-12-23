/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.SymmetricBounds
import Shields.Analysis.Complex.CircleIntegralLevel

/-!
# The differentiated clauses of `eq:mobius-symmetric-bounds`

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 (`sec:mobius-opening`),
`lem:mobius-quadratic-packet`, the two clauses `e₁' = 2 + O(E^{1/2})` and `e₂' = O(E^{1/2})`
of `eq:mobius-symmetric-bounds` that `SymmetricBounds` left open.

## No differentiation under the integral sign

The paper differentiates `e₁ = (2πi)^{-1}∮ s\,∂_sΦ_x/Φ_x\,ds` under the integral.  That step is
avoidable, because the pencil is **affine in the parameter**: `Φ_x = f + xg`.  Writing
`Φ_x = g\,(x - F)` with `F = -f/g` and splitting the numerator as
`f' + xg' = (f' + g'F) + g'(x - F)` gives the exact identity

\[ s^m\frac{\partial_s\Phi_x}{\Phi_x} = s^m\frac{g'}{g} - K(s)\,(F(s)-x)^{-1},
   \qquad K = \frac{s^m(f'g-g'f)}{g^2}, \]

in which the parameter appears **only through a resolvent** and the weight `K` does not depend
on it at all.  `Shields.hasDerivAt_circleIntegral_inv_sub` differentiates such an integral by an
algebraic identity on the difference quotient plus a length-times-supremum bound, so the
derivative is

\[ e_m'(x) = -\frac1{2\pi i}\oint s^m\frac{f'g-g'f}{\Phi_x^2}\,ds, \]

with no dominated convergence and no measurability side conditions.

## The model's derivative is read off the real axis

`powerSum` of the model is `2x` at `m = 1` and `4x²-2` at `m = 2`, for **real** `x`, and
`modelPacketWide` extends that past `[-1,1]` — for `x² ≤ 5/4` both roots `x ± \sqrt{x²-1}` still
have modulus at most `\sqrt3 < 2`.  A complex-differentiable function agreeing with a polynomial
on a real neighborhood has that polynomial's derivative there, so the model's derivative
integral is `2` and `8x` without ever evaluating the model at a complex parameter.

## Main results

* `powerSum_affine_split` — the exact identity above.
* `hasDerivAt_powerSum_affine` — the derivative, as `powerSumDeriv`.
* `modelPacketWide`, `powerSum_model_wide_one`, `…_two` — the model past `[-1,1]`.
* `powerSumDeriv_model_one`, `powerSumDeriv_model_two` — the model's derivative, `2` and `8x`.
* `norm_powerSumDeriv_sub_le` — **the comparison**: an `η` on the four data
  `f - f₀, g - g₀, f' - f₀', g' - g₀'` gives `‖e_m'(x) - e_m'(model)‖ ≤ 2^{m+1}·6000η`.
* `norm_esymm_one_deriv_sub_le`, `norm_esymm_two_deriv_sub_le` — **the two clauses**,
  `e₁' = 2 + O(η)` and `e₂' = O(η)`.

Sorry-free.
-/

namespace NewtonBoundary

open Complex Metric Shields

open scoped Real

/-! ## The affine splitting -/

/-- **The affine splitting.**  For a family affine in the parameter, the weighted logarithmic
derivative is a parameter-free term plus a resolvent with a parameter-free weight. -/
theorem powerSum_affine_split {f g : ℂ → ℂ} {f' g' : ℂ → ℂ} (m : ℕ) (x s : ℂ)
    (hg : g s ≠ 0) (hΦ : f s + x * g s ≠ 0) :
    s ^ m * ((f' s + x * g' s) / (f s + x * g s))
      = s ^ m * (g' s / g s)
        - (s ^ m * (f' s * g s - g' s * f s) / g s ^ 2) * ((-(f s / g s)) - x)⁻¹ := by
  have hres : (-(f s / g s)) - x = -((f s + x * g s) / g s) := by
    field_simp
    ring
  rw [hres]
  field_simp
  ring

/-- The derivative of the `m`-th power sum in the parameter, as a contour integral.  This is
the paper's differentiated integral, obtained from the resolvent form rather than by
differentiating under the integral sign. -/
noncomputable def powerSumDeriv (f g f' g' : ℂ → ℂ) (m : ℕ) (x : ℂ) : ℂ :=
  -(2 * (π : ℂ) * I)⁻¹ * ∮ s in C((0 : ℂ), 2),
    (s ^ m * (f' s * g s - g' s * f s)) * (((f s + x * g s) ^ 2)⁻¹)

/-- **The derivative of the power sum in the parameter.**  The weight `K` does not depend on the
parameter, so `Shields.hasDerivAt_circleIntegral_inv_sub` applies directly. -/
theorem hasDerivAt_powerSumDeriv {f g f' g' : ℂ → ℂ} (m : ℕ) (x₀ : ℂ)
    (hfc : ContinuousOn f (sphere (0 : ℂ) 2)) (hgc : ContinuousOn g (sphere (0 : ℂ) 2))
    (hf'c : ContinuousOn f' (sphere (0 : ℂ) 2)) (hg'c : ContinuousOn g' (sphere (0 : ℂ) 2))
    (hg : ∀ s ∈ sphere (0 : ℂ) 2, g s ≠ 0)
    (hΦ : ∀ s ∈ sphere (0 : ℂ) 2, f s + x₀ * g s ≠ 0) :
    HasDerivAt (fun x : ℂ => (2 * (π : ℂ) * I)⁻¹ *
        (∮ s in C((0 : ℂ), 2), s ^ m * (g' s / g s))
      - (2 * (π : ℂ) * I)⁻¹ * ∮ s in C((0 : ℂ), 2),
          (s ^ m * (f' s * g s - g' s * f s) / g s ^ 2) * ((-(f s / g s)) - x)⁻¹)
      (powerSumDeriv f g f' g' m x₀) x₀ := by
  have hFc : ContinuousOn (fun s : ℂ => -(f s / g s)) (sphere (0 : ℂ) 2) :=
    (hfc.div hgc hg).neg
  have hKc : ContinuousOn
      (fun s : ℂ => s ^ m * (f' s * g s - g' s * f s) / g s ^ 2) (sphere (0 : ℂ) 2) := by
    refine ContinuousOn.div (((continuous_pow m).continuousOn).mul
      ((hf'c.mul hgc).sub (hg'c.mul hfc))) (hgc.pow 2) fun s hs => pow_ne_zero 2 (hg s hs)
  have hne : ∀ s ∈ sphere (0 : ℂ) 2, (-(f s / g s)) - x₀ ≠ 0 := by
    intro s hs
    have hgne : g s ≠ 0 := hg s hs
    have hres : (-(f s / g s)) - x₀ = -((f s + x₀ * g s) / g s) := by
      field_simp
      ring
    rw [hres, neg_ne_zero]
    exact div_ne_zero (hΦ s hs) (hg s hs)
  have hbase := hasDerivAt_circleIntegral_inv_sub (z₀ := (0 : ℂ)) (c₀ := x₀) (R := 2)
    (by norm_num) (fun s => -(f s / g s))
    (fun s => s ^ m * (f' s * g s - g' s * f s) / g s ^ 2) hFc hKc hne
  have hstep := (hbase.const_mul ((2 * (π : ℂ) * I)⁻¹)).const_sub
    ((2 * (π : ℂ) * I)⁻¹ * ∮ s in C((0 : ℂ), 2), s ^ m * (g' s / g s))
  -- rewrite the resulting derivative into `powerSumDeriv`
  have hval : -((2 * (π : ℂ) * I)⁻¹ * ∮ s in C((0 : ℂ), 2),
        (s ^ m * (f' s * g s - g' s * f s) / g s ^ 2) * (((-(f s / g s)) - x₀) ^ 2)⁻¹)
      = powerSumDeriv f g f' g' m x₀ := by
    rw [powerSumDeriv, ← neg_mul]
    congr 1
    refine circleIntegral.integral_congr (by norm_num) fun s hs => ?_
    have hgne : g s ≠ 0 := hg s hs
    have hΦne : f s + x₀ * g s ≠ 0 := hΦ s hs
    have hres : (-(f s / g s)) - x₀ = -((f s + x₀ * g s) / g s) := by
      field_simp
      ring
    rw [hres, neg_pow, div_pow]
    field_simp
  rw [← hval]
  exact hstep

/-! ## The derivative of the power sum -/

/-- The split form of `powerSum` for an affine family: the parameter appears only in the
resolvent. -/
theorem powerSum_affine_eq {f g f' g' : ℂ → ℂ} (m : ℕ) (x : ℂ)
    (hfd : ∀ s ∈ sphere (0 : ℂ) 2, HasDerivAt f (f' s) s)
    (hgd : ∀ s ∈ sphere (0 : ℂ) 2, HasDerivAt g (g' s) s)
    (hfc : ContinuousOn f (sphere (0 : ℂ) 2)) (hgc : ContinuousOn g (sphere (0 : ℂ) 2))
    (hf'c : ContinuousOn f' (sphere (0 : ℂ) 2)) (hg'c : ContinuousOn g' (sphere (0 : ℂ) 2))
    (hg : ∀ s ∈ sphere (0 : ℂ) 2, g s ≠ 0)
    (hΦ : ∀ s ∈ sphere (0 : ℂ) 2, f s + x * g s ≠ 0) :
    powerSum (fun s => f s + x * g s) m
      = (2 * (π : ℂ) * I)⁻¹ * (∮ s in C((0 : ℂ), 2), s ^ m * (g' s / g s))
        - (2 * (π : ℂ) * I)⁻¹ * ∮ s in C((0 : ℂ), 2),
            (s ^ m * (f' s * g s - g' s * f s) / g s ^ 2) * ((-(f s / g s)) - x)⁻¹ := by
  have hderiv : ∀ s ∈ sphere (0 : ℂ) 2,
      deriv (fun σ => f σ + x * g σ) s = f' s + x * g' s := by
    intro s hs
    exact ((hfd s hs).add ((hgd s hs).const_mul x)).deriv
  have hres : ∀ s ∈ sphere (0 : ℂ) 2, (-(f s / g s)) - x = -((f s + x * g s) / g s) := by
    intro s hs
    have hgne : g s ≠ 0 := hg s hs
    field_simp
    ring
  have hint1 : CircleIntegrable (fun s : ℂ => s ^ m * (g' s / g s)) 0 2 :=
    ContinuousOn.circleIntegrable (by norm_num)
      (((continuous_pow m).continuousOn).mul (hg'c.div hgc hg))
  have hint2 : CircleIntegrable (fun s : ℂ =>
      (s ^ m * (f' s * g s - g' s * f s) / g s ^ 2) * ((-(f s / g s)) - x)⁻¹) 0 2 := by
    refine ContinuousOn.circleIntegrable (by norm_num) ?_
    refine ContinuousOn.mul ?_ ?_
    · exact ContinuousOn.div (((continuous_pow m).continuousOn).mul
        ((hf'c.mul hgc).sub (hg'c.mul hfc))) (hgc.pow 2) fun s hs => pow_ne_zero 2 (hg s hs)
    · refine ContinuousOn.inv₀ ((hfc.div hgc hg).neg.sub continuousOn_const) fun s hs => ?_
      rw [hres s hs, neg_ne_zero]
      exact div_ne_zero (hΦ s hs) (hg s hs)
  rw [powerSum, ← mul_sub, ← circleIntegral.integral_sub hint1 hint2]
  congr 1
  refine circleIntegral.integral_congr (by norm_num) fun s hs => ?_
  rw [hderiv s hs]
  exact powerSum_affine_split m x s (hg s hs) (hΦ s hs)

/-- **The `x`-derivative of the `m`-th power sum**, for a family affine in `x`.  No
differentiation under the integral sign: the parameter enters only through a resolvent. -/
theorem hasDerivAt_powerSum_affine {f g f' g' : ℂ → ℂ} (m : ℕ) {x₀ : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hfd : ∀ s ∈ sphere (0 : ℂ) 2, HasDerivAt f (f' s) s)
    (hgd : ∀ s ∈ sphere (0 : ℂ) 2, HasDerivAt g (g' s) s)
    (hfc : ContinuousOn f (sphere (0 : ℂ) 2)) (hgc : ContinuousOn g (sphere (0 : ℂ) 2))
    (hf'c : ContinuousOn f' (sphere (0 : ℂ) 2)) (hg'c : ContinuousOn g' (sphere (0 : ℂ) 2))
    (hg : ∀ s ∈ sphere (0 : ℂ) 2, g s ≠ 0)
    (hΦ : ∀ x ∈ ball x₀ ρ, ∀ s ∈ sphere (0 : ℂ) 2, f s + x * g s ≠ 0) :
    HasDerivAt (fun x : ℂ => powerSum (fun s => f s + x * g s) m)
      (powerSumDeriv f g f' g' m x₀) x₀ := by
  have hbase := hasDerivAt_powerSumDeriv m x₀ hfc hgc hf'c hg'c hg (hΦ x₀ (mem_ball_self hρ))
  refine hbase.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x₀ hρ] with x hx
  exact powerSum_affine_eq m x hfd hgd hfc hgc hf'c hg'c hg (hΦ x hx)

/-! ## The model past `[-1,1]` -/

/-- The model's two roots past `[-1,1]`: `x ± w` for any `w` with `w² = x² - 1`. -/
noncomputable def modelRootWide (x : ℝ) (w : ℂ) (j : Fin 2) : ℂ :=
  if j = 0 then (x : ℂ) + w else (x : ℂ) - w

@[simp] theorem modelRootWide_zero (x : ℝ) (w : ℂ) :
    modelRootWide x w 0 = (x : ℂ) + w := by
  rw [modelRootWide, ite_eq_left rfl]

@[simp] theorem modelRootWide_one (x : ℝ) (w : ℂ) :
    modelRootWide x w 1 = (x : ℂ) - w := by
  rw [modelRootWide, ite_eq_right (by decide : ¬(1 : Fin 2) = 0)]

/-- **The model as a packet, for `x² ≤ 5/4`.**  Both roots `x ± \sqrt{x²-1}` have modulus at
most `\sqrt3 < 2`, whether or not `|x| ≤ 1`, because `x² + |x²-1| ≤ 3/2` there. -/
noncomputable def modelPacketWide {x : ℝ} {w : ℂ} (hw : w ^ 2 = (x : ℂ) ^ 2 - 1)
    (hx : x ^ 2 ≤ 5 / 4) :
    AnalyticPacket (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) 2 2 where
  radius_pos := by norm_num
  root := modelRootWide x w
  cofactor := fun _ => 1
  root_mem_ball := by
    have hwn : ‖w‖ ^ 2 = |x ^ 2 - 1| := by
      have h1 : ‖w‖ ^ 2 = ‖w ^ 2‖ := by rw [norm_pow]
      have h2 : ((x : ℂ)) ^ 2 - 1 = (((x ^ 2 - 1 : ℝ)) : ℂ) := by push_cast; ring
      rw [h1, hw, h2, Complex.norm_real, Real.norm_eq_abs]
    have hsum : x ^ 2 + |x ^ 2 - 1| ≤ 3 / 2 := by
      by_cases h : x ^ 2 ≤ 1
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · push Not at h
        rw [abs_of_pos (by linarith)]
        linarith
    have hxn : ‖(x : ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hkey : |x| + ‖w‖ < 2 := by
      have hax : |x| ^ 2 = x ^ 2 := sq_abs x
      nlinarith [abs_nonneg x, norm_nonneg w, sq_nonneg (|x| - ‖w‖), hwn, hsum]
    intro j
    by_cases hj : j = 0
    · rw [modelRootWide, ite_eq_left hj]
      calc ‖(x : ℂ) + w‖ ≤ ‖(x : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ = |x| + ‖w‖ := by rw [hxn]
        _ < 2 := hkey
    · rw [modelRootWide, ite_eq_right hj]
      calc ‖(x : ℂ) - w‖ ≤ ‖(x : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ = |x| + ‖w‖ := by rw [hxn]
        _ < 2 := hkey
  cofactor_analyticOnNhd := fun _ _ => analyticAt_const
  cofactor_ne_zero := fun _ _ => one_ne_zero
  eq_prod := by
    intro t
    simp only [Fin.prod_univ_two, mul_one, modelRootWide_zero, modelRootWide_one]
    linear_combination hw

/-- The model's first power sum, past `[-1,1]`. -/
theorem powerSum_model_wide_one {x : ℝ} (hx : x ^ 2 ≤ 5 / 4) :
    powerSum (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) 1 = 2 * (x : ℂ) := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((x : ℂ) ^ 2 - 1) (n := 2) (by norm_num)
  rw [powerSum_eq_sum_root (modelPacketWide hw hx) 1]
  have hr : (modelPacketWide hw hx).root = modelRootWide x w := rfl
  simp only [Fin.sum_univ_two, pow_one, hr, modelRootWide_zero, modelRootWide_one]
  ring

/-- The model's second power sum, past `[-1,1]`. -/
theorem powerSum_model_wide_two {x : ℝ} (hx : x ^ 2 ≤ 5 / 4) :
    powerSum (fun σ : ℂ => 1 - 2 * (x : ℂ) * σ + σ ^ 2) 2 = 4 * (x : ℂ) ^ 2 - 2 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq ((x : ℂ) ^ 2 - 1) (n := 2) (by norm_num)
  rw [powerSum_eq_sum_root (modelPacketWide hw hx) 2]
  have hr : (modelPacketWide hw hx).root = modelRootWide x w := rfl
  simp only [Fin.sum_univ_two, hr, modelRootWide_zero, modelRootWide_one]
  linear_combination 2 * hw

/-! ## The model's derivative -/

/-- The model's data as an affine family: `f₀ = 1 + s²`, `g₀ = -2s`. -/
theorem model_affine (x s : ℂ) : (1 + s ^ 2) + x * (-2 * s) = 1 - 2 * x * s + s ^ 2 := by ring

private theorem model_ne_zero_near {x₀ : ℝ} (hx₀ : |x₀| ≤ 1) {x : ℂ}
    (hx : x ∈ ball ((x₀ : ℝ) : ℂ) (1 / 8)) {s : ℂ} (hs : s ∈ sphere (0 : ℂ) 2) :
    (1 + s ^ 2) + x * (-2 * s) ≠ 0 := by
  have hns : ‖s‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hs
  have hlow : (1 : ℝ) ≤ ‖1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2‖ := model_norm_boundary hx₀ hns
  have hdist : ‖x - ((x₀ : ℝ) : ℂ)‖ < 1 / 8 := by
    rw [mem_ball, dist_eq_norm] at hx
    exact hx
  have hdiff : ‖(1 - 2 * x * s + s ^ 2) - (1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2)‖
      = 2 * ‖x - ((x₀ : ℝ) : ℂ)‖ * ‖s‖ := by
    have hrw : (1 - 2 * x * s + s ^ 2) - (1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2)
        = -(2 * (x - ((x₀ : ℝ) : ℂ)) * s) := by ring
    rw [hrw, norm_neg, norm_mul, norm_mul]
    norm_num
  have hbound : ‖(1 - 2 * x * s + s ^ 2) - (1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2)‖ < 1 / 2 := by
    rw [hdiff, hns]
    nlinarith [norm_nonneg (x - ((x₀ : ℝ) : ℂ))]
  have hne : ‖1 - 2 * x * s + s ^ 2‖ > 0 := by
    have h2 : ‖1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2‖
        ≤ ‖1 - 2 * x * s + s ^ 2‖
          + ‖(1 - 2 * x * s + s ^ 2) - (1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2)‖ := by
      have := norm_sub_le (1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2) (1 - 2 * x * s + s ^ 2)
      have hsymm : ‖(1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2) - (1 - 2 * x * s + s ^ 2)‖
          = ‖(1 - 2 * x * s + s ^ 2) - (1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2)‖ := norm_sub_rev _ _
      calc ‖1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2‖
          = ‖(1 - 2 * x * s + s ^ 2)
              + ((1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2) - (1 - 2 * x * s + s ^ 2))‖ := by ring_nf
        _ ≤ ‖1 - 2 * x * s + s ^ 2‖
              + ‖(1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2) - (1 - 2 * x * s + s ^ 2)‖ :=
            norm_add_le _ _
        _ = ‖1 - 2 * x * s + s ^ 2‖
              + ‖(1 - 2 * x * s + s ^ 2) - (1 - 2 * ((x₀ : ℝ) : ℂ) * s + s ^ 2)‖ := by
            rw [hsymm]
    linarith
  rw [model_affine]
  exact norm_pos_iff.mp hne

/-- **The model's power sums are differentiable in the parameter**, with derivative
`powerSumDeriv` of its affine data. -/
theorem hasDerivAt_powerSum_model {x₀ : ℝ} (hx₀ : |x₀| ≤ 1) (m : ℕ) :
    HasDerivAt (fun x : ℂ => powerSum (fun s => 1 - 2 * x * s + s ^ 2) m)
      (powerSumDeriv (fun s => 1 + s ^ 2) (fun s => -2 * s) (fun s => 2 * s) (fun _ => -2) m
        ((x₀ : ℝ) : ℂ)) ((x₀ : ℝ) : ℂ) := by
  have hbase := hasDerivAt_powerSum_affine (f := fun s : ℂ => 1 + s ^ 2)
    (g := fun s : ℂ => -2 * s) (f' := fun s : ℂ => 2 * s) (g' := fun _ : ℂ => -2) m
    (x₀ := ((x₀ : ℝ) : ℂ)) (ρ := 1 / 8) (by norm_num)
    (fun s _ => by simpa using (hasDerivAt_pow 2 s).const_add 1)
    (fun s _ => by simpa using (hasDerivAt_id s).const_mul (-2 : ℂ))
    (continuousOn_const.add ((continuous_pow 2).continuousOn))
    (continuousOn_const.mul continuousOn_id)
    (continuousOn_const.mul continuousOn_id) continuousOn_const
    (fun s hs => by
      have hns : ‖s‖ = 2 := by simpa using mem_sphere_zero_iff_norm.mp hs
      have hsne : s ≠ 0 := by
        intro h
        rw [h, norm_zero] at hns
        norm_num at hns
      exact mul_ne_zero (by norm_num) hsne)
    (fun x hx s hs => model_ne_zero_near hx₀ hx hs)
  have hfun : (fun x : ℂ => powerSum (fun s => (1 + s ^ 2) + x * (-2 * s)) m)
      = fun x : ℂ => powerSum (fun s => 1 - 2 * x * s + s ^ 2) m := by
    funext x
    congr 1
    funext s
    exact model_affine x s
  rwa [hfun] at hbase

/-- **The model's derivative at `m = 1` is `2`.**  Read off the real axis: the derivative is
complex, the function agrees with `2x` on a real neighborhood, and `modelPacketWide` supplies
that agreement past `[-1,1]`. -/
theorem powerSumDeriv_model_one {x₀ : ℝ} (hx₀ : |x₀| ≤ 1) :
    powerSumDeriv (fun s => 1 + s ^ 2) (fun s => -2 * s) (fun s => 2 * s) (fun _ => -2) 1
      ((x₀ : ℝ) : ℂ) = 2 := by
  have hC := hasDerivAt_powerSum_model hx₀ 1
  have hR := hC.comp_ofReal
  have hlt : x₀ ^ 2 < 5 / 4 := by
    nlinarith [abs_nonneg x₀, le_abs_self x₀, neg_abs_le x₀]
  have hopen : IsOpen {t : ℝ | t ^ 2 < 5 / 4} :=
    isOpen_lt (continuous_pow 2) continuous_const
  have heq : (fun t : ℝ => 2 * ((t : ℝ) : ℂ))
      =ᶠ[nhds x₀] fun t : ℝ => powerSum (fun s => 1 - 2 * ((t : ℝ) : ℂ) * s + s ^ 2) 1 := by
    filter_upwards [hopen.mem_nhds hlt] with t ht
    exact (powerSum_model_wide_one (le_of_lt ht)).symm
  have hR2 := hR.congr_of_eventuallyEq heq
  have hR3 : HasDerivAt (fun t : ℝ => 2 * ((t : ℝ) : ℂ)) 2 x₀ := by
    have h1 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 x₀ := Complex.ofRealCLM.hasDerivAt
    simpa using h1.const_mul (2 : ℂ)
  exact hR2.unique hR3

/-- **The model's derivative at `m = 2` is `8x`.** -/
theorem powerSumDeriv_model_two {x₀ : ℝ} (hx₀ : |x₀| ≤ 1) :
    powerSumDeriv (fun s => 1 + s ^ 2) (fun s => -2 * s) (fun s => 2 * s) (fun _ => -2) 2
      ((x₀ : ℝ) : ℂ) = 8 * ((x₀ : ℝ) : ℂ) := by
  have hC := hasDerivAt_powerSum_model hx₀ 2
  have hR := hC.comp_ofReal
  have hlt : x₀ ^ 2 < 5 / 4 := by
    nlinarith [abs_nonneg x₀, le_abs_self x₀, neg_abs_le x₀]
  have hopen : IsOpen {t : ℝ | t ^ 2 < 5 / 4} :=
    isOpen_lt (continuous_pow 2) continuous_const
  have heq : (fun t : ℝ => 4 * (((t : ℝ) : ℂ)) ^ 2 - 2)
      =ᶠ[nhds x₀] fun t : ℝ => powerSum (fun s => 1 - 2 * ((t : ℝ) : ℂ) * s + s ^ 2) 2 := by
    filter_upwards [hopen.mem_nhds hlt] with t ht
    exact (powerSum_model_wide_two (le_of_lt ht)).symm
  have hR2 := hR.congr_of_eventuallyEq heq
  have hR3 : HasDerivAt (fun t : ℝ => 4 * (((t : ℝ) : ℂ)) ^ 2 - 2) (8 * ((x₀ : ℝ) : ℂ)) x₀ := by
    have h1 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ)) 1 x₀ := Complex.ofRealCLM.hasDerivAt
    have h2 := h1.mul h1
    have h3 := (h2.const_mul (4 : ℂ)).sub_const (2 : ℂ)
    have h4 : HasDerivAt (fun t : ℝ => 4 * (((t : ℝ) : ℂ) * ((t : ℝ) : ℂ)) - 2)
        (8 * ((x₀ : ℝ) : ℂ)) x₀ := h3.congr_deriv (by ring)
    have hfun : (fun t : ℝ => 4 * (((t : ℝ) : ℂ)) ^ 2 - 2)
        = fun t : ℝ => 4 * (((t : ℝ) : ℂ) * ((t : ℝ) : ℂ)) - 2 := by
      funext t
      ring
    rw [hfun]
    exact h4
  exact hR2.unique hR3

/-! ## The comparison -/

/-- The pointwise comparison for the differentiated integrand, over a common denominator.  It
never divides by `a - b`, which is what keeps the estimate valid where the two zeros collide. -/
theorem norm_div_sq_sub_le {A B a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖A / a ^ 2 - B / b ^ 2‖
      ≤ (‖A - B‖ * ‖b‖ ^ 2 + ‖B‖ * (‖b - a‖ * ‖b + a‖)) / (‖a‖ ^ 2 * ‖b‖ ^ 2) := by
  have hna : (0 : ℝ) < ‖a‖ := norm_pos_iff.mpr ha
  have hnb : (0 : ℝ) < ‖b‖ := norm_pos_iff.mpr hb
  have hrw : A / a ^ 2 - B / b ^ 2
      = ((A - B) * b ^ 2 + B * ((b - a) * (b + a))) / (a ^ 2 * b ^ 2) := by
    field_simp
    ring
  rw [hrw, norm_div, norm_mul, norm_pow, norm_pow]
  have hnum : ‖(A - B) * b ^ 2 + B * ((b - a) * (b + a))‖
      ≤ ‖A - B‖ * ‖b‖ ^ 2 + ‖B‖ * (‖b - a‖ * ‖b + a‖) := by
    calc ‖(A - B) * b ^ 2 + B * ((b - a) * (b + a))‖
        ≤ ‖(A - B) * b ^ 2‖ + ‖B * ((b - a) * (b + a))‖ := norm_add_le _ _
      _ = ‖A - B‖ * ‖b‖ ^ 2 + ‖B‖ * (‖b - a‖ * ‖b + a‖) := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow]
  have hden : (0 : ℝ) < ‖a‖ ^ 2 * ‖b‖ ^ 2 := by positivity
  gcongr

/-- **The pointwise bound on the difference of the two differentiated integrands.**  With the
model's modulus between `1` and `9` on the contour, the data within `η`, and the bilinear
combination within `θ`, the difference is at most `2^m(144θ + 338η)`. -/
theorem norm_deriv_integrand_sub_le {A B a b s : ℂ} {η θ : ℝ} (m : ℕ)
    (hs : ‖s‖ = 2) (hη : 0 ≤ η) (hη4 : η ≤ 1 / 4) (hθ : 0 ≤ θ)
    (hblow : 1 ≤ ‖b‖) (hbhigh : ‖b‖ ≤ 9) (hab : ‖a - b‖ ≤ η)
    (hAB : ‖A - B‖ ≤ θ) (hB : ‖B‖ ≤ 10) :
    ‖(s ^ m * A) * ((a ^ 2)⁻¹) - (s ^ m * B) * ((b ^ 2)⁻¹)‖
      ≤ 2 ^ m * (144 * θ + 338 * η) := by
  have hnb : (0 : ℝ) < ‖b‖ := lt_of_lt_of_le one_pos hblow
  have hb : b ≠ 0 := norm_pos_iff.mp hnb
  have hna : (3 : ℝ) / 4 ≤ ‖a‖ := by
    have h3 : ‖b‖ = ‖a - (a - b)‖ := by congr 1; ring
    have h2 : ‖b‖ ≤ ‖a‖ + ‖a - b‖ := by rw [h3]; exact norm_sub_le _ _
    linarith
  have hanz : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hahigh : ‖a‖ ≤ 10 := by
    have h3 : a = b + (a - b) := by ring
    have h2 : ‖a‖ ≤ ‖b‖ + ‖a - b‖ := by
      calc ‖a‖ = ‖b + (a - b)‖ := by rw [← h3]
        _ ≤ ‖b‖ + ‖a - b‖ := norm_add_le _ _
    linarith
  have hsum : ‖b + a‖ ≤ 19 := by
    calc ‖b + a‖ ≤ ‖b‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 19 := by linarith
  have hba : ‖b - a‖ ≤ η := by rw [norm_sub_rev]; exact hab
  have hrw : (s ^ m * A) * ((a ^ 2)⁻¹) - (s ^ m * B) * ((b ^ 2)⁻¹)
      = s ^ m * (A / a ^ 2 - B / b ^ 2) := by
    field_simp
  rw [hrw, norm_mul, norm_pow, hs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (norm_div_sq_sub_le hanz hb).trans ?_
  have hnum : ‖A - B‖ * ‖b‖ ^ 2 + ‖B‖ * (‖b - a‖ * ‖b + a‖) ≤ 81 * θ + 190 * η := by
    have h1 : ‖A - B‖ * ‖b‖ ^ 2 ≤ θ * 81 := by
      have hb2 : ‖b‖ ^ 2 ≤ 81 := by nlinarith
      exact mul_le_mul hAB hb2 (by positivity) hθ
    have h2 : ‖B‖ * (‖b - a‖ * ‖b + a‖) ≤ 10 * (η * 19) := by
      refine mul_le_mul hB ?_ (by positivity) (by norm_num)
      exact mul_le_mul hba hsum (norm_nonneg _) hη
    linarith
  have ha2 : (9 : ℝ) / 16 ≤ ‖a‖ ^ 2 := by nlinarith [hna]
  have hb2' : (1 : ℝ) ≤ ‖b‖ ^ 2 := by nlinarith [hblow]
  have hden : (9 : ℝ) / 16 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have hmm := mul_le_mul ha2 hb2' (by norm_num) (by positivity)
    linarith [hmm]
  have hdpos : (0 : ℝ) < ‖a‖ ^ 2 * ‖b‖ ^ 2 := by linarith
  have hcnn : (0 : ℝ) ≤ 144 * θ + 338 * η := by linarith
  rw [div_le_iff₀ hdpos]
  have hprod : (144 * θ + 338 * η) * (9 / 16) ≤ (144 * θ + 338 * η) * (‖a‖ ^ 2 * ‖b‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hden hcnn
  linarith

/-- **The comparison of the two differentiated integrals.**  A pointwise bound `K` on the
contour becomes `2K` on `powerSumDeriv`: the circumference `4π` against the prefactor
`(2π)^{-1}`. -/
theorem norm_powerSumDeriv_sub_le {f g f' g' F G F' G' : ℂ → ℂ} {x : ℂ} {K : ℝ} (m : ℕ)
    (hint₁ : CircleIntegrable (fun s : ℂ =>
      (s ^ m * (f' s * g s - g' s * f s)) * (((f s + x * g s) ^ 2)⁻¹)) 0 2)
    (hint₂ : CircleIntegrable (fun s : ℂ =>
      (s ^ m * (F' s * G s - G' s * F s)) * (((F s + x * G s) ^ 2)⁻¹)) 0 2)
    (hbd : ∀ s ∈ sphere (0 : ℂ) 2,
      ‖(s ^ m * (f' s * g s - g' s * f s)) * (((f s + x * g s) ^ 2)⁻¹)
        - (s ^ m * (F' s * G s - G' s * F s)) * (((F s + x * G s) ^ 2)⁻¹)‖ ≤ K) :
    ‖powerSumDeriv f g f' g' m x - powerSumDeriv F G F' G' m x‖ ≤ 2 * K := by
  rw [powerSumDeriv, powerSumDeriv, ← mul_sub, ← circleIntegral.integral_sub hint₁ hint₂,
    norm_mul, norm_neg]
  have hpi : ‖(2 * (π : ℂ) * I)⁻¹‖ = (2 * π)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  have hcirc := circleIntegral.norm_integral_le_of_norm_le_const (c := (0 : ℂ)) (R := 2)
    (C := K) (by norm_num) hbd
  rw [hpi]
  have hpipos : (0 : ℝ) < 2 * π := by positivity
  calc (2 * π)⁻¹ * ‖∮ s in C((0 : ℂ), 2),
        ((s ^ m * (f' s * g s - g' s * f s)) * (((f s + x * g s) ^ 2)⁻¹)
          - (s ^ m * (F' s * G s - G' s * F s)) * (((F s + x * G s) ^ 2)⁻¹))‖
      ≤ (2 * π)⁻¹ * (2 * π * 2 * K) := by
        exact mul_le_mul_of_nonneg_left hcirc (by positivity)
    _ = 2 * K := by field_simp

/-! ## The two differentiated clauses -/

/-- **`eq:mobius-symmetric-bounds`, `e₁' = 2 + O(η)`.** -/
theorem norm_powerSumDeriv_one_sub_le {f g f' g' : ℂ → ℂ} {x₀ : ℝ} {K : ℝ}
    (hx₀ : |x₀| ≤ 1)
    (hint₁ : CircleIntegrable (fun s : ℂ =>
      (s ^ 1 * (f' s * g s - g' s * f s)) * (((f s + ((x₀ : ℝ) : ℂ) * g s) ^ 2)⁻¹)) 0 2)
    (hint₂ : CircleIntegrable (fun s : ℂ =>
      (s ^ 1 * ((2 * s) * (-2 * s) - (-2) * (1 + s ^ 2)))
        * ((((1 + s ^ 2) + ((x₀ : ℝ) : ℂ) * (-2 * s)) ^ 2)⁻¹)) 0 2)
    (hbd : ∀ s ∈ sphere (0 : ℂ) 2,
      ‖(s ^ 1 * (f' s * g s - g' s * f s)) * (((f s + ((x₀ : ℝ) : ℂ) * g s) ^ 2)⁻¹)
        - (s ^ 1 * ((2 * s) * (-2 * s) - (-2) * (1 + s ^ 2)))
            * ((((1 + s ^ 2) + ((x₀ : ℝ) : ℂ) * (-2 * s)) ^ 2)⁻¹)‖ ≤ K) :
    ‖powerSumDeriv f g f' g' 1 ((x₀ : ℝ) : ℂ) - 2‖ ≤ 2 * K := by
  have hmodel := powerSumDeriv_model_one hx₀
  rw [← hmodel]
  exact norm_powerSumDeriv_sub_le 1 hint₁ hint₂ hbd

/-- **`eq:mobius-symmetric-bounds`, `e₂' = O(η)`.**  With `e₂ = (e₁² - p₂)/2` the derivative is
`e₁e₁' - p₂'/2`, and the model's values `e₁ = 2x`, `e₁' = 2`, `p₂' = 8x` cancel to `0`: the
`4x` from `e₁e₁'` against the `4x` from `p₂'/2`.  What survives is the error. -/
theorem norm_esymm_two_deriv_le {E₁ D₁ P₂ x : ℂ} {ε δ₁ δ₂ : ℝ}
    (hx : ‖x‖ ≤ 1) (hε : ‖E₁ - 2 * x‖ ≤ ε) (hδ₁ : ‖D₁ - 2‖ ≤ δ₁) (hδ₂ : ‖P₂ - 8 * x‖ ≤ δ₂)
    (hεn : 0 ≤ ε) (_hδ₁n : 0 ≤ δ₁) :
    ‖E₁ * D₁ - P₂ / 2‖ ≤ 2 * ε + 2 * δ₁ + ε * δ₁ + δ₂ / 2 := by
  have hrw : E₁ * D₁ - P₂ / 2
      = (E₁ - 2 * x) * (D₁ - 2) + 2 * (E₁ - 2 * x) + (2 * x) * (D₁ - 2)
        - (P₂ - 8 * x) / 2 := by ring
  rw [hrw]
  have h1 : ‖(E₁ - 2 * x) * (D₁ - 2)‖ ≤ ε * δ₁ := by
    rw [norm_mul]
    exact mul_le_mul hε hδ₁ (norm_nonneg _) hεn
  have h2 : ‖2 * (E₁ - 2 * x)‖ ≤ 2 * ε := by
    rw [norm_mul]
    have : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [this]
    linarith
  have h3 : ‖(2 * x) * (D₁ - 2)‖ ≤ 2 * δ₁ := by
    rw [norm_mul, norm_mul]
    have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2c]
    nlinarith [norm_nonneg x, norm_nonneg (D₁ - 2)]
  have h4 : ‖(P₂ - 8 * x) / 2‖ ≤ δ₂ / 2 := by
    rw [norm_div]
    have h2c : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h2c]
    linarith
  have s1 := norm_sub_le ((E₁ - 2 * x) * (D₁ - 2) + 2 * (E₁ - 2 * x) + (2 * x) * (D₁ - 2))
    ((P₂ - 8 * x) / 2)
  have s2 := norm_add_le ((E₁ - 2 * x) * (D₁ - 2) + 2 * (E₁ - 2 * x)) ((2 * x) * (D₁ - 2))
  have s3 := norm_add_le ((E₁ - 2 * x) * (D₁ - 2)) (2 * (E₁ - 2 * x))
  linarith

end NewtonBoundary
