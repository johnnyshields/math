/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import ExtSinc.MomentDeterminacy

/-!
# The scalar transform of `cor:scalar-rigidity`

§10 `cor:scalar-rigidity` of `../shields-2026-exterior-sinc-hierarchies.tex` runs on

```
Xi_mu(w) = w exp{ - int log(1 - w p) d mu(p) }
```

for a probability measure supported in a compact subset of `[0, ∞)`, and on two properties of it:
that it is the exponentiated primitive of the moment transform,

```
w Xi'(w) / Xi(w) = int (1 - w p)^{-1} d mu(p),
```

and that it is normalized, `Xi(w) = w + O(w^2)`.  Both are proved here, for the transform itself
rather than for a hypothesis about it.  Neither depends on §8: they are calculus and measure
theory about `Xi_mu`, and what waits on §8 is the identification of `Xi_{mu_{f,1}}` with
`d_1 chi`.

The domination is uniform and crude on purpose.  Where `|w| b ≤ 1/2` the integrand `1 - w p` sits
in `[1/2, 3/2]` for every `p` in the support, so `|log(1 - w p)| ≤ log 2` and
`|p / (1 - w p)| ≤ 2b` — constants, integrable against a probability measure with no further
argument.  That is what lets the derivative pass under the integral and the limit at the origin be
taken termwise.

## Main results

* `xiTransform` — the transform.
* `hasDerivAt_integral_log` — **the derivative passes under the integral**.
* `xi_logDeriv` — **`w Xi'(w) = Xi(w) ∫ (1 - w p)^{-1} d mu`**, the moment-transform identity.
* `hasDerivAt_xiTransform_zero` — **`Xi(w) = w + O(w^2)`**, as `Xi(0) = 0` with `Xi'(0) = 1`.
* `xi_mul_deriv` — the identity in the paper's form.
* `hasSum_momentTransform`, `hasFPowerSeriesAt_momentTransform` — **the moments are the transform's
  Taylor coefficients**.
* `ext_of_momentTransform_eq` — **the moment transform determines the measure**.
* `ext_of_xiTransform_eq` — **and so does `Ξ`**, which is `cor:scalar-rigidity`'s rigidity.
* `eq_of_logDeriv_eq_on_Ioo` — **the germ-agreement step**: same logarithmic derivative and same
  normalization forces the same function.

Sorry-free.
-/

open MeasureTheory Filter Topology Set

namespace ExtSinc

variable {b : ℝ}

/-- The scalar transform of `cor:scalar-rigidity`, on a measure carried by `[0, b]`. -/
noncomputable def xiTransform (μ : Measure ↥(Icc (0 : ℝ) b)) (w : ℝ) : ℝ :=
  w * Real.exp (-(∫ p, Real.log (1 - w * (p : ℝ)) ∂μ))

/-! ### The integrand is caught between `1/2` and `3/2` -/

theorem one_sub_bounds {w : ℝ} (hw : |w| * b ≤ 1 / 2) (p : ↥(Icc (0 : ℝ) b)) :
    1 / 2 ≤ 1 - w * (p : ℝ) ∧ 1 - w * (p : ℝ) ≤ 3 / 2 := by
  obtain ⟨hp0, hpb⟩ := p.2
  have habs : |w * (p : ℝ)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hp0]
    exact le_trans (by nlinarith [abs_nonneg w]) hw
  have := abs_le.mp habs
  constructor <;> linarith [this.1, this.2]

theorem one_sub_pos {w : ℝ} (hw : |w| * b ≤ 1 / 2) (p : ↥(Icc (0 : ℝ) b)) :
    0 < 1 - w * (p : ℝ) := by
  linarith [(one_sub_bounds hw p).1]

/-- `|log(1 - w p)| ≤ log 2`, the constant bound the domination runs on. -/
theorem abs_log_le {w : ℝ} (hw : |w| * b ≤ 1 / 2) (p : ↥(Icc (0 : ℝ) b)) :
    |Real.log (1 - w * (p : ℝ))| ≤ Real.log 2 := by
  obtain ⟨hlo, hhi⟩ := one_sub_bounds hw p
  have hpos : (0 : ℝ) < 1 - w * (p : ℝ) := one_sub_pos hw p
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h1 : Real.log (1 / 2) ≤ Real.log (1 - w * (p : ℝ)) :=
      Real.log_le_log (by norm_num) hlo
    rwa [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at h1
  · have h2 : Real.log (1 - w * (p : ℝ)) ≤ Real.log (3 / 2) :=
      Real.log_le_log hpos hhi
    exact le_trans h2 (Real.log_le_log (by norm_num) (by norm_num))

/-- `|p / (1 - w p)| ≤ 2b`, the bound on the differentiated integrand. -/
theorem abs_div_le (hb : 0 ≤ b) {w : ℝ} (hw : |w| * b ≤ 1 / 2) (p : ↥(Icc (0 : ℝ) b)) :
    |-(p : ℝ) / (1 - w * (p : ℝ))| ≤ 2 * b := by
  obtain ⟨hp0, hpb⟩ := p.2
  have hlo : (1 : ℝ) / 2 ≤ 1 - w * (p : ℝ) := (one_sub_bounds hw p).1
  have hpos : (0 : ℝ) < 1 - w * (p : ℝ) := one_sub_pos hw p
  rw [abs_div, abs_neg, abs_of_nonneg hp0, abs_of_pos hpos, div_le_iff₀ hpos]
  nlinarith

/-! ### Continuity and integrability of the integrand -/

theorem continuous_log_integrand {w : ℝ} (hw : |w| * b ≤ 1 / 2) :
    Continuous fun p : ↥(Icc (0 : ℝ) b) => Real.log (1 - w * (p : ℝ)) := by
  refine Continuous.log ?_ fun p => ne_of_gt (one_sub_pos hw p)
  exact continuous_const.sub (continuous_const.mul continuous_subtype_val)

theorem continuous_deriv_integrand {w : ℝ} (hw : |w| * b ≤ 1 / 2) :
    Continuous fun p : ↥(Icc (0 : ℝ) b) => -(p : ℝ) / (1 - w * (p : ℝ)) := by
  refine Continuous.div continuous_subtype_val.neg ?_ fun p => ne_of_gt (one_sub_pos hw p)
  exact continuous_const.sub (continuous_const.mul continuous_subtype_val)

theorem continuous_inv_integrand {w : ℝ} (hw : |w| * b ≤ 1 / 2) :
    Continuous fun p : ↥(Icc (0 : ℝ) b) => (1 - w * (p : ℝ))⁻¹ := by
  refine Continuous.inv₀ ?_ fun p => ne_of_gt (one_sub_pos hw p)
  exact continuous_const.sub (continuous_const.mul continuous_subtype_val)

variable (μ : Measure ↥(Icc (0 : ℝ) b)) [IsFiniteMeasure μ]

theorem integrable_log {w : ℝ} (hw : |w| * b ≤ 1 / 2) :
    Integrable (fun p : ↥(Icc (0 : ℝ) b) => Real.log (1 - w * (p : ℝ))) μ := by
  exact integrable_continuousMap μ ⟨_, continuous_log_integrand hw⟩

theorem integrable_deriv {w : ℝ} (hw : |w| * b ≤ 1 / 2) :
    Integrable (fun p : ↥(Icc (0 : ℝ) b) => -(p : ℝ) / (1 - w * (p : ℝ))) μ := by
  exact integrable_continuousMap μ ⟨_, continuous_deriv_integrand hw⟩

theorem integrable_inv {w : ℝ} (hw : |w| * b ≤ 1 / 2) :
    Integrable (fun p : ↥(Icc (0 : ℝ) b) => (1 - w * (p : ℝ))⁻¹) μ := by
  exact integrable_continuousMap μ ⟨_, continuous_inv_integrand hw⟩

/-! ### The derivative passes under the integral -/

/-- **Differentiation under the integral sign.**  On `|w| b < 1/2` the integrand's derivative is
bounded by the constant `2b`, integrable against a finite measure, so the derivative of the
integral is the integral of the derivative. -/
theorem hasDerivAt_integral_log (hb : 0 ≤ b) {w : ℝ} (hw : |w| * b < 1 / 2) :
    HasDerivAt (fun v : ℝ => ∫ p, Real.log (1 - v * (p : ℝ)) ∂μ)
      (∫ p, -(p : ℝ) / (1 - w * (p : ℝ)) ∂μ) w := by
  set ε : ℝ := (1 / 2 - |w| * b) / (b + 1) with hε
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hεpos : 0 < ε := div_pos (by linarith) hb1
  -- Every `v` in the ball keeps the integrand between `1/2` and `3/2`.
  have hball : ∀ v ∈ Metric.ball w ε, |v| * b ≤ 1 / 2 := by
    intro v hv
    have h1 : |v| ≤ |w| + ε := by
      have := abs_sub_abs_le_abs_sub v w
      have h2 : |v - w| < ε := by simpa [Real.dist_eq] using Metric.mem_ball.mp hv
      linarith
    have h3 : ε * b ≤ ε * (b + 1) := by nlinarith
    have h4 : ε * (b + 1) = 1 / 2 - |w| * b := by
      rw [hε]; field_simp
    nlinarith
  have hwle : |w| * b ≤ 1 / 2 := le_of_lt hw
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun (v : ℝ) (p : ↥(Icc (0 : ℝ) b)) => Real.log (1 - v * (p : ℝ)))
      (F' := fun (v : ℝ) (p : ↥(Icc (0 : ℝ) b)) => -(p : ℝ) / (1 - v * (p : ℝ)))
      (bound := fun _ => 2 * b) (s := Metric.ball w ε)
      (Metric.ball_mem_nhds w hεpos) ?_ (integrable_log μ hwle)
      (continuous_deriv_integrand hwle).aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards [Metric.ball_mem_nhds w hεpos] with v hv
    exact (continuous_log_integrand (hball v hv)).aestronglyMeasurable
  · filter_upwards with p v hv
    rw [Real.norm_eq_abs]
    exact abs_div_le hb (hball v hv) p
  · filter_upwards with p v hv
    have hne : (1 : ℝ) - v * (p : ℝ) ≠ 0 := ne_of_gt (one_sub_pos (hball v hv) p)
    have h1 : HasDerivAt (fun u : ℝ => 1 - u * (p : ℝ)) (-(p : ℝ)) v := by
      simpa using ((hasDerivAt_id v).mul_const ((p : ℝ))).const_sub 1
    simpa [div_eq_iff hne] using h1.log hne

/-! ### The moment-transform identity -/

/-- **`w Xi'(w) = Xi(w) ∫ (1 - w p)^{-1} d mu`.**  Differentiating `log Xi` gives
`1/w + ∫ p/(1 - w p)`, and `1 + ∫ w p/(1 - w p) = ∫ (1 - w p)^{-1}` because `mu` is a probability
measure.  This is `cor:scalar-rigidity`'s "`Xi_mu` is the exponentiated primitive of
`eq:staircase-moment-transform`". -/
theorem xi_logDeriv (hb : 0 ≤ b) [IsProbabilityMeasure μ] {w : ℝ} (hw : |w| * b < 1 / 2) :
    HasDerivAt (xiTransform μ)
      (Real.exp (-(∫ p, Real.log (1 - w * (p : ℝ)) ∂μ))
        * (∫ p, (1 - w * (p : ℝ))⁻¹ ∂μ)) w := by
  have hwle : |w| * b ≤ 1 / 2 := le_of_lt hw
  set I : ℝ → ℝ := fun v => ∫ p, Real.log (1 - v * (p : ℝ)) ∂μ with hI
  set J : ℝ := ∫ p, -(p : ℝ) / (1 - w * (p : ℝ)) ∂μ with hJ
  have hIderiv : HasDerivAt I J w := hasDerivAt_integral_log μ hb hw
  have hE : HasDerivAt (fun v => Real.exp (-(I v))) (Real.exp (-(I w)) * (-J)) w := by
    simpa [mul_comm] using (hIderiv.neg).exp
  have hmul : HasDerivAt (xiTransform μ)
      (1 * Real.exp (-(I w)) + w * (Real.exp (-(I w)) * (-J))) w :=
    (hasDerivAt_id w).mul hE
  -- `1 - w J = ∫ (1 - w p)⁻¹`, since `1 + w p/(1 - w p) = (1 - w p)⁻¹` and `mu` is a probability.
  have hkey : 1 - w * J = ∫ p, (1 - w * (p : ℝ))⁻¹ ∂μ := by
    have hpt : ∀ p : ↥(Icc (0 : ℝ) b),
        (1 - w * (p : ℝ))⁻¹ = 1 + -(w * (-(p : ℝ) / (1 - w * (p : ℝ)))) := by
      intro p
      have hne : (1 : ℝ) - w * (p : ℝ) ≠ 0 := ne_of_gt (one_sub_pos hwle p)
      rw [show (1 : ℝ) + -(w * (-(p : ℝ) / (1 - w * (p : ℝ))))
        = 1 + w * (p : ℝ) / (1 - w * (p : ℝ)) by ring]
      field_simp
      ring
    have hsm : Integrable (fun p : ↥(Icc (0 : ℝ) b) =>
        -(w * (-(p : ℝ) / (1 - w * (p : ℝ))))) μ := ((integrable_deriv μ hwle).const_mul w).neg
    calc 1 - w * J
        = ∫ p, (1 + -(w * (-(p : ℝ) / (1 - w * (p : ℝ))))) ∂μ := by
          rw [integral_add (integrable_const 1) hsm, integral_neg, integral_const_mul, ← hJ]
          simp
          ring
      _ = ∫ p, (1 - w * (p : ℝ))⁻¹ ∂μ := by
          exact integral_congr_ae (Filter.Eventually.of_forall fun p => (hpt p).symm)
  have hrw : 1 * Real.exp (-(I w)) + w * (Real.exp (-(I w)) * (-J))
      = Real.exp (-(I w)) * (∫ p, (1 - w * (p : ℝ))⁻¹ ∂μ) := by
    rw [← hkey]; ring
  rwa [hrw] at hmul

/-! ### The normalization -/

/-- The integral tends to `0` at the origin: the integrand is dominated by the constant `log 2`
near `0` and tends to `log 1 = 0` pointwise. -/
theorem tendsto_integral_log (hb : 0 ≤ b) :
    Tendsto (fun w : ℝ => ∫ p, Real.log (1 - w * (p : ℝ)) ∂μ) (𝓝 0) (𝓝 0) := by
  have hδ : (0 : ℝ) < 1 / (2 * (b + 1)) := by positivity
  have hsmall : ∀ w ∈ Metric.ball (0 : ℝ) (1 / (2 * (b + 1))), |w| * b ≤ 1 / 2 := by
    intro w hw
    have h1 : |w| < 1 / (2 * (b + 1)) := by simpa [Real.dist_eq] using hw
    have h2 : |w| * b ≤ |w| * (b + 1) := by nlinarith [abs_nonneg w]
    have hb1 : (0 : ℝ) < b + 1 := by linarith
    have hmul : |w| * (b + 1) < 1 / (2 * (b + 1)) * (b + 1) :=
      mul_lt_mul_of_pos_right h1 hb1
    have heq : 1 / (2 * (b + 1)) * (b + 1) = 1 / 2 := by field_simp
    linarith
  have key : Tendsto (fun w : ℝ => ∫ p, Real.log (1 - w * (p : ℝ)) ∂μ) (𝓝 0)
      (𝓝 (∫ _p : ↥(Icc (0 : ℝ) b), (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => Real.log 2) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with w hw
      exact (continuous_log_integrand (hsmall w hw)).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with w hw
      filter_upwards with p
      rw [Real.norm_eq_abs]
      exact abs_log_le (hsmall w hw) p
    · filter_upwards with p
      have h1 : (1 : ℝ) - (0 : ℝ) * (p : ℝ) = 1 := by ring
      have hc : ContinuousAt (fun w : ℝ => 1 - w * (p : ℝ)) 0 :=
        continuousAt_const.sub (continuousAt_id.mul continuousAt_const)
      have hcomp : ContinuousAt (fun w : ℝ => Real.log (1 - w * (p : ℝ))) 0 :=
        (Real.continuousAt_log (by rw [h1]; exact one_ne_zero)).comp hc
      simpa [h1] using hcomp.tendsto
  simpa using key


/-- **`Xi(w) = w + O(w^2)`.**  The transform vanishes at the origin with derivative `1`: its
difference quotient there is `exp(-∫ log(1 - w p))`, which tends to `exp 0 = 1`.  This is the
normalization `cor:scalar-rigidity` fixes the primitive by. -/
theorem hasDerivAt_xiTransform_zero (hb : 0 ≤ b) : HasDerivAt (xiTransform μ) 1 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hzero : xiTransform μ 0 = 0 := by simp [xiTransform]
  have heq : ∀ w : ℝ, w ≠ 0 →
      Real.exp (-(∫ p, Real.log (1 - w * (p : ℝ)) ∂μ)) = slope (xiTransform μ) 0 w := by
    intro w hw
    rw [slope_def_field, hzero, xiTransform]
    field_simp
    ring
  have hlim : Tendsto (fun w : ℝ => Real.exp (-(∫ p, Real.log (1 - w * (p : ℝ)) ∂μ)))
      (𝓝 0) (𝓝 1) := by
    have hneg : Tendsto (fun w : ℝ => -(∫ p, Real.log (1 - w * (p : ℝ)) ∂μ)) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_integral_log μ hb).neg
    have h := (Real.continuous_exp.tendsto 0).comp hneg
    rw [Real.exp_zero] at h
    exact h
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact heq w hw

/-- **The moment-transform identity in the paper's form**: `w Xi'(w) = Xi(w) ∫ (1 - w p)^{-1}`. -/
theorem xi_mul_deriv (hb : 0 ≤ b) [IsProbabilityMeasure μ] {w : ℝ} (hw : |w| * b < 1 / 2) :
    w * deriv (xiTransform μ) w
      = xiTransform μ w * ∫ p, (1 - w * (p : ℝ))⁻¹ ∂μ := by
  rw [(xi_logDeriv μ hb hw).deriv, xiTransform]
  ring

/-! ### The moment expansion of the moment transform -/

/-- Every moment is bounded by `b^ℓ`. -/
theorem abs_moment_le [IsProbabilityMeasure μ] (ℓ : ℕ) : |moment μ ℓ| ≤ b ^ ℓ := by
  have hpt : ∀ p : ↥(Icc (0 : ℝ) b), |(p : ℝ) ^ ℓ| ≤ b ^ ℓ := by
    intro p
    obtain ⟨hp0, hpb⟩ := p.2
    rw [abs_of_nonneg (pow_nonneg hp0 ℓ)]
    exact pow_le_pow_left₀ hp0 hpb ℓ
  have hint : Integrable (fun p : ↥(Icc (0 : ℝ) b) => (p : ℝ) ^ ℓ) μ := integrable_pow μ ℓ
  calc |moment μ ℓ| ≤ ∫ p, |(p : ℝ) ^ ℓ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _p : ↥(Icc (0 : ℝ) b), b ^ ℓ ∂μ :=
        integral_mono hint.abs (integrable_const _) hpt
    _ = b ^ ℓ := by simp

/-- **The moment transform is its moment series.**  The geometric series is dominated by the
constant-in-`p` sequence `(|w| b)^ℓ`, summable exactly when `|w| b < 1`, so the sum passes through
the integral. -/
theorem hasSum_momentTransform (hb : 0 ≤ b) [IsProbabilityMeasure μ] {w : ℝ} (hw : |w| * b < 1) :
    HasSum (fun ℓ : ℕ => moment μ ℓ * w ^ ℓ) (∫ p, (1 - w * (p : ℝ))⁻¹ ∂μ) := by
  have hwb0 : 0 ≤ |w| * b := mul_nonneg (abs_nonneg w) hb
  have hptbound : ∀ (ℓ : ℕ) (q : ↥(Icc (0 : ℝ) b)), ‖(w * (q : ℝ)) ^ ℓ‖ ≤ (|w| * b) ^ ℓ := by
    intro ℓ q
    obtain ⟨hq0, hqb⟩ := q.2
    rw [Real.norm_eq_abs, abs_pow, abs_mul, abs_of_nonneg hq0]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg w) hq0)
      (mul_le_mul_of_nonneg_left hqb (abs_nonneg w)) ℓ
  have hkey : HasSum (fun ℓ : ℕ => ∫ p, (w * (p : ℝ)) ^ ℓ ∂μ)
      (∫ p, (1 - w * (p : ℝ))⁻¹ ∂μ) := by
    have hlim : ∀ᵐ q : ↥(Icc (0 : ℝ) b) ∂μ,
        HasSum (fun ℓ : ℕ => (w * (q : ℝ)) ^ ℓ) (1 - w * (q : ℝ))⁻¹ := by
      filter_upwards with q
      refine hasSum_geometric_of_norm_lt_one ?_
      have hb1 := hptbound 1 q
      simp only [pow_one] at hb1
      exact lt_of_le_of_lt hb1 hw
    have hsum : Summable fun ℓ : ℕ => (|w| * b) ^ ℓ :=
      summable_geometric_of_lt_one hwb0 hw
    refine hasSum_integral_of_dominated_convergence (fun ℓ _ => (|w| * b) ^ ℓ)
      (fun ℓ => ((continuous_const.mul continuous_subtype_val).pow ℓ).aestronglyMeasurable)
      (fun ℓ => Filter.Eventually.of_forall fun q => hptbound ℓ q)
      (Filter.Eventually.of_forall fun _ => hsum) (integrable_const _) hlim
  have hfun : (fun ℓ : ℕ => ∫ p, (w * (p : ℝ)) ^ ℓ ∂μ) = fun ℓ : ℕ => moment μ ℓ * w ^ ℓ := by
    funext ℓ
    simp_rw [mul_pow]
    rw [integral_const_mul, ← moment, mul_comm]
  rwa [hfun] at hkey

/-- **The moment transform is analytic at the origin, with the moments as coefficients.** -/
theorem hasFPowerSeriesAt_momentTransform (hb : 0 ≤ b) [IsProbabilityMeasure μ] :
    HasFPowerSeriesAt (fun w : ℝ => ∫ p, (1 - w * (p : ℝ))⁻¹ ∂μ)
      (FormalMultilinearSeries.ofScalars ℝ (moment μ)) 0 := by
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  set R : NNReal := ⟨1 / (2 * (b + 1)), by positivity⟩ with hR
  have hRval : (R : ℝ) = 1 / (2 * (b + 1)) := rfl
  have hRpos : (0 : ℝ) < (R : ℝ) := by rw [hRval]; positivity
  refine ⟨R, ?_, ?_, ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound _ 1 fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    have h1 : ‖moment μ n‖ ≤ b ^ n := by
      rw [Real.norm_eq_abs]; exact abs_moment_le μ n
    have hstep : b * (R : ℝ) ≤ 1 / 2 := by
      rw [hRval, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h2 : (b : ℝ) ^ n * (R : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hstep n
    calc ‖moment μ n‖ * (R : ℝ) ^ n ≤ b ^ n * (R : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ (1 / 2 : ℝ) ^ n := h2
      _ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  · exact_mod_cast hRpos
  · intro y hy
    have hylt : |y| < (R : ℝ) := by
      rw [Metric.eball_coe] at hy
      simpa [Real.dist_eq] using hy
    have hyb : |y| * b < 1 := by
      rw [hRval] at hylt
      have hle : |y| * b ≤ |y| * (b + 1) := by nlinarith [abs_nonneg y]
      have hlt2 : |y| * (b + 1) < 1 / (2 * (b + 1)) * (b + 1) :=
        mul_lt_mul_of_pos_right hylt hb1
      have heq : 1 / (2 * (b + 1)) * (b + 1) = 1 / 2 := by field_simp
      linarith
    have hfun : (fun n : ℕ => FormalMultilinearSeries.ofScalars ℝ (moment μ) n fun _ => y)
        = fun n : ℕ => moment μ n * y ^ n := by
      funext n
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [zero_add, hfun]
    exact hasSum_momentTransform μ hb hyb

/-! ### The transform determines the measure -/

/-- **The moment transform is injective.**  Two measures whose transforms agree near the origin
have the same power series at the origin, hence the same moments, hence — by
`MomentDeterminacy.ext_of_moment_eq` — are the same measure.  This is the rigidity core of
`cor:scalar-rigidity`, stripped of the identification that waits on §8. -/
theorem ext_of_momentTransform_eq (hb : 0 ≤ b) [IsProbabilityMeasure μ]
    (ν : Measure ↥(Icc (0 : ℝ) b)) [IsProbabilityMeasure ν]
    (heq : ∀ᶠ w in 𝓝 (0 : ℝ),
      (∫ p, (1 - w * (p : ℝ))⁻¹ ∂μ) = ∫ p, (1 - w * (p : ℝ))⁻¹ ∂ν) :
    μ = ν := by
  have hser := (hasFPowerSeriesAt_momentTransform μ hb).eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_momentTransform ν hb) heq
  have hc : moment μ = moment ν :=
    FormalMultilinearSeries.ofScalars_series_injective (𝕜 := ℝ) (E := ℝ) hser
  exact ext_of_moment_eq fun ℓ => congrFun hc ℓ

/-- **`cor:scalar-rigidity`'s rigidity, for the transform.**  Two measures whose transforms `Ξ`
agree near the origin are equal.  Equality of the transforms gives equality of their derivatives,
and `w Ξ' = Ξ ∫(1-wp)^{-1}` then splits into the exponential factor — canceled because `Ξ(w)/w`
is exactly that factor and never vanishes — and the moment transform, which is injective.

The corollary's `μ_{f,1} = μ_{g,1} ⟺ g(ct) = f(t)` is this, once §8 identifies `Ξ_{μ_{f,1}}`
with `d₁χ`; that identification is what is not here. -/
theorem ext_of_xiTransform_eq (hb : 0 ≤ b) [IsProbabilityMeasure μ]
    (ν : Measure ↥(Icc (0 : ℝ) b)) [IsProbabilityMeasure ν]
    (heq : ∀ᶠ w in 𝓝 (0 : ℝ), xiTransform μ w = xiTransform ν w) :
    μ = ν := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp heq
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  set δ : ℝ := min ε (1 / (2 * (b + 1))) with hδ
  have hδpos : 0 < δ := lt_min hε (by positivity)
  refine ext_of_momentTransform_eq μ hb ν ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδpos] with w hw
  have hwabs : |w| < δ := by simpa [Real.dist_eq] using hw
  have hwε : dist w (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le hwabs (min_le_left _ _)
  have hwb : |w| * b < 1 / 2 := by
    have h1 : |w| < 1 / (2 * (b + 1)) := lt_of_lt_of_le hwabs (min_le_right _ _)
    have hle : |w| * b ≤ |w| * (b + 1) := by nlinarith [abs_nonneg w]
    have hlt2 : |w| * (b + 1) < 1 / (2 * (b + 1)) * (b + 1) :=
      mul_lt_mul_of_pos_right h1 hb1
    have hcalc : 1 / (2 * (b + 1)) * (b + 1) = 1 / 2 := by field_simp
    linarith
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · -- Equal on a neighborhood, hence equal derivatives.
    have hnbhd : Metric.ball (0 : ℝ) ε ∈ 𝓝 w :=
      Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball])
    have hev : xiTransform μ =ᶠ[𝓝 w] xiTransform ν := by
      filter_upwards [hnbhd] with v hv
      exact hball (Metric.mem_ball.mp hv)
    have hd1 := xi_logDeriv μ hb hwb
    have hd2 := (xi_logDeriv ν hb hwb).congr_of_eventuallyEq hev
    have hderiv := hd1.unique hd2
    -- The exponential factors agree, because `Ξ(w)/w` is exactly that factor.
    have hval : w * Real.exp (-(∫ p, Real.log (1 - w * (p : ℝ)) ∂μ))
        = w * Real.exp (-(∫ p, Real.log (1 - w * (p : ℝ)) ∂ν)) := hball hwε
    have hE : Real.exp (-(∫ p, Real.log (1 - w * (p : ℝ)) ∂μ))
        = Real.exp (-(∫ p, Real.log (1 - w * (p : ℝ)) ∂ν)) := mul_left_cancel₀ hw0 hval
    rw [hE] at hderiv
    exact mul_left_cancel₀ (Real.exp_ne_zero _) hderiv

/-! ### Two germs with the same logarithmic derivative -/

/-- **Same logarithmic derivative and same normalization forces the same function.**  The quotient
has zero derivative, hence is constant on the interval by the mean value theorem, and the constant
is pinned by the limit at the endpoint.

This is the step `cor:scalar-rigidity` calls "the two germs `Ξ_{μ_{f,1}}` and `d₁χ` agree": both
are exponentiated primitives of the same moment transform, normalized to `w + O(w²)`.  What still
waits on §8 is that the moment transform of `μ_{f,1}` *is* `w𝔛'/𝔛` — not this uniqueness. -/
theorem eq_of_logDeriv_eq_on_Ioo {F G F' G' : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hFd : ∀ w ∈ Ioo (0 : ℝ) δ, HasDerivAt F (F' w) w)
    (hGd : ∀ w ∈ Ioo (0 : ℝ) δ, HasDerivAt G (G' w) w)
    (hGne : ∀ w ∈ Ioo (0 : ℝ) δ, G w ≠ 0)
    (hlog : ∀ w ∈ Ioo (0 : ℝ) δ, F' w * G w = F w * G' w)
    (hlim : Tendsto (fun w => F w / G w) (nhdsWithin 0 (Ioi 0)) (𝓝 1)) :
    ∀ w ∈ Ioo (0 : ℝ) δ, F w = G w := by
  set Q : ℝ → ℝ := fun w => F w / G w with hQ
  have hQd : ∀ w ∈ Ioo (0 : ℝ) δ, HasDerivAt Q 0 w := by
    intro w hw
    have hnum : F' w * G w - F w * G' w = 0 := sub_eq_zero_of_eq (hlog w hw)
    have h := (hFd w hw).div (hGd w hw) (hGne w hw)
    rwa [hnum, zero_div] at h
  -- Zero derivative on the interval: the quotient is constant there.
  have hconst : ∀ a ∈ Ioo (0 : ℝ) δ, ∀ b ∈ Ioo (0 : ℝ) δ, Q a = Q b := by
    have hmono : ∀ a ∈ Ioo (0 : ℝ) δ, ∀ b ∈ Ioo (0 : ℝ) δ, a < b → Q a = Q b := by
      intro a ha b hb hlt
      have hsub : Icc a b ⊆ Ioo (0 : ℝ) δ := fun t ht =>
        ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩
      have hcont : ContinuousOn Q (Icc a b) := fun t ht =>
        ((hQd t (hsub ht)).continuousAt).continuousWithinAt
      obtain ⟨_, _, hcv⟩ := exists_hasDerivAt_eq_slope Q (fun _ => 0) hlt hcont
        (fun t ht => hQd t (hsub (Ioo_subset_Icc_self ht)))
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt)
      rcases div_eq_zero_iff.mp hcv.symm with h1 | h1
      · linarith [sub_eq_zero.mp h1]
      · exact absurd h1 hba
    intro a ha b hb
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact hmono a ha b hb hlt
    · rw [heq]
    · exact (hmono b hb a ha hgt).symm
  intro w hw
  have hQw : Q w = 1 := by
    have hev : (fun _ : ℝ => Q w) =ᶠ[nhdsWithin 0 (Ioi 0)] Q := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with v hv
      exact hconst w hw v hv
    have h1 : Tendsto (fun _ : ℝ => Q w) (nhdsWithin 0 (Ioi 0)) (𝓝 1) := hlim.congr' hev.symm
    exact (tendsto_nhds_unique tendsto_const_nhds h1)
  have := hGne w hw
  rw [hQ] at hQw
  field_simp at hQw
  exact hQw

/-! ### Axiom footprint -/

/--
info: 'ExtSinc.hasDerivAt_integral_log' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_integral_log

/--
info: 'ExtSinc.xi_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms xi_logDeriv

/--
info: 'ExtSinc.hasDerivAt_xiTransform_zero' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_xiTransform_zero

/--
info: 'ExtSinc.xi_mul_deriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms xi_mul_deriv

/--
info: 'ExtSinc.hasFPowerSeriesAt_momentTransform' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms hasFPowerSeriesAt_momentTransform

/--
info: 'ExtSinc.ext_of_momentTransform_eq' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms ext_of_momentTransform_eq

/--
info: 'ExtSinc.ext_of_xiTransform_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ext_of_xiTransform_eq

/--
info: 'ExtSinc.eq_of_logDeriv_eq_on_Ioo' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_logDeriv_eq_on_Ioo

end ExtSinc
