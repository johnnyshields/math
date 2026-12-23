/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.ModelCharge
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The charge density at a general interface

`InterfaceCharge` proves the dichotomy of `prop:collision-filter` and `ModelCharge` computes the
mean-value defect in the *linear* model `d(w) = s·Re w`, getting `(s/π)|R|`.  What was recorded as
out of reach was the **density** — the jump in the normal derivative — because the textbook route
runs through the divergence theorem on a `C¹` domain and the co-area formula, and Mathlib has the
first only on a box and the second not at all.

Neither is needed.  Both statements are *local* facts about `d = Re F` at a regular point of
`{d = 0}`, and differentiability at that point supplies them — the mean-value statement asking in
addition only that `F` be continuous on one small disc, never that it be analytic:

* `tendsto_abs_sheetGap_div_right`, `tendsto_abs_sheetGap_div_left` — the one-sided normal
  derivatives of `|d|` at an interface point are `±‖F'(c)‖`, so the **jump is `2‖F'(c)‖`** and the
  jump for `½|d|` is `‖F'(c)‖ = |∇d(c)|`.  This is the density.
* `circleAverage_abs_re_linear` — the circle average of `|Re(a(w - c))|` about `c` is
  `(2/π)‖a‖|R|`, the linear model at an arbitrary amplitude and phase, reached from
  `integral_abs_cos_two_pi` by a rotation of the integration variable.
* `tendsto_circleAverage_abs_re_div` — **the general Morse interface has the model's rate.**  The
  mean-value defect of `½|d|` at `c` is `(‖F'(c)‖/π)R + o(R)`, so `1/π` is not an artifact of the
  linear model: it is the constant at every interface point where `F'(c) ≠ 0`.

Together these say the charge sits on the interface curve: the defect grows at rate `|∇d(c)|/π` per
unit radius, which is exactly `∫_{|w - c| < R} log(R/|w - c|) dμ` for `μ = (|∇d|/2π)H¹⌞{d = 0}` ---
the factor `2` between the rate and the `H¹`-density being the one the logarithmic kernel
contributes, `∫_{-R}^{R} log(R/|t|) dt = 2R`.  So a co-area computation has no freedom left in the
constant.  What is still *not* here is the identification of the charge *as* that measure, which
needs a Riesz decomposition and is a separate absence from either of the two named above.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Real Set Topology

namespace EdreiClass

variable {F : ℂ → ℂ} {c : ℂ}

/-! ### The normal direction

`d = Re F` has gradient `conj (F' c)` as a complex number, so the unit normal to `{d = 0}` at `c` is
`conj (F' c)/‖F' c‖` and the directional derivative of `d` along it is `‖F' c‖`.
-/

/-- **The unit normal to the interface** at a point where `F' c ≠ 0`. -/
noncomputable def interfaceNormal (F : ℂ → ℂ) (c : ℂ) : ℂ :=
  (starRingEnd ℂ) (deriv F c) / (‖deriv F c‖ : ℂ)

/-- The normal is a unit vector. -/
theorem norm_interfaceNormal (h : deriv F c ≠ 0) : ‖interfaceNormal F c‖ = 1 := by
  rw [interfaceNormal, norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (norm_pos_iff.mpr h), div_self (norm_ne_zero_iff.mpr h)]

/-- The directional derivative of `d = Re F` along the normal is `‖F' c‖`. -/
theorem re_deriv_mul_interfaceNormal (h : deriv F c ≠ 0) :
    (deriv F c * interfaceNormal F c).re = ‖deriv F c‖ := by
  have hne : (‖deriv F c‖ : ℂ) ≠ 0 := by
    simpa using norm_ne_zero_iff.mpr h
  rw [interfaceNormal, mul_div_assoc']
  rw [Complex.mul_conj]
  rw [Complex.normSq_eq_norm_sq]
  push_cast
  rw [pow_two, mul_div_assoc, div_self hne, mul_one]
  simp

/-- The gap `t ↦ d (c + t·n)` along the normal, as a real function of a real parameter. -/
noncomputable def sheetGap (F : ℂ → ℂ) (c : ℂ) (t : ℝ) : ℝ :=
  (F (c + (t : ℂ) * interfaceNormal F c)).re

/-- **The gap has derivative `‖F' c‖` along the normal.**  Three links: the real path into `ℂ`, the
holomorphic `F`, and the `ℝ`-linear `re`. -/
theorem hasDerivAt_sheetGap (hF : DifferentiableAt ℂ F c) (h : deriv F c ≠ 0) :
    HasDerivAt (sheetGap F c) ‖deriv F c‖ 0 := by
  set n : ℂ := interfaceNormal F c with hn
  have hpath : HasDerivAt (fun t : ℝ => c + (t : ℂ) * n) n 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const n).const_add c
  have hcomp : HasDerivAt (fun t : ℝ => F (c + (t : ℂ) * n)) (n * deriv F c) 0 := by
    have h2 : HasDerivAt F (deriv F c) ((fun t : ℝ => c + (t : ℂ) * n) 0) := by
      simpa using hF.hasDerivAt
    simpa [Function.comp_def, smul_eq_mul] using h2.scomp (0 : ℝ) hpath
  have hre := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) hcomp
  have hval : (Complex.reCLM (n * deriv F c)) = ‖deriv F c‖ := by
    rw [Complex.reCLM_apply, mul_comm]
    exact re_deriv_mul_interfaceNormal h
  rw [← hval]
  exact hre

/-- The gap vanishes at the interface point. -/
theorem sheetGap_zero (h0 : (F c).re = 0) : sheetGap F c 0 = 0 := by
  simp [sheetGap, h0]

/-! ### The one-sided normal derivatives of `|d|`

`|d|` is not differentiable across the interface, and the whole content of the density is the size
of the failure: the two one-sided derivatives are `±‖F' c‖`, so the jump is `2‖F' c‖`.
-/

/-- The slope of the gap at the interface point, which is the derivative because the gap vanishes
there. -/
theorem tendsto_sheetGap_div (hF : DifferentiableAt ℂ F c) (h : deriv F c ≠ 0)
    (h0 : (F c).re = 0) :
    Tendsto (fun t : ℝ => sheetGap F c t / t) (𝓝[≠] 0) (𝓝 ‖deriv F c‖) := by
  refine ((hasDerivAt_sheetGap hF h).tendsto_slope).congr fun t => ?_
  rw [slope_def_field, sheetGap_zero h0]
  simp

/-- The slope of `|d|` in absolute value converges to `‖F' c‖` from either side. -/
theorem tendsto_abs_sheetGap_div_abs (hF : DifferentiableAt ℂ F c) (h : deriv F c ≠ 0)
    (h0 : (F c).re = 0) :
    Tendsto (fun t : ℝ => |sheetGap F c t / t|) (𝓝[≠] 0) (𝓝 ‖deriv F c‖) := by
  have h1 := (tendsto_sheetGap_div hF h h0).abs
  rwa [abs_of_nonneg (norm_nonneg _)] at h1

/-- **The right-hand normal derivative of `|d|` is `‖F' c‖`.** -/
theorem tendsto_abs_sheetGap_div_right (hF : DifferentiableAt ℂ F c) (h : deriv F c ≠ 0)
    (h0 : (F c).re = 0) :
    Tendsto (fun t : ℝ => |sheetGap F c t| / t) (𝓝[>] 0) (𝓝 ‖deriv F c‖) := by
  have hsub : Tendsto (fun t : ℝ => |sheetGap F c t / t|) (𝓝[>] 0) (𝓝 ‖deriv F c‖) :=
    (tendsto_abs_sheetGap_div_abs hF h h0).mono_left
      (nhdsWithin_mono 0 fun t ht => ne_of_gt ht)
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [abs_div, abs_of_pos (show (0:ℝ) < t from ht)]

/-- **The left-hand normal derivative of `|d|` is `-‖F' c‖`.** -/
theorem tendsto_abs_sheetGap_div_left (hF : DifferentiableAt ℂ F c) (h : deriv F c ≠ 0)
    (h0 : (F c).re = 0) :
    Tendsto (fun t : ℝ => |sheetGap F c t| / t) (𝓝[<] 0) (𝓝 (-‖deriv F c‖)) := by
  have hsub : Tendsto (fun t : ℝ => |sheetGap F c t / t|) (𝓝[<] 0) (𝓝 ‖deriv F c‖) :=
    (tendsto_abs_sheetGap_div_abs hF h h0).mono_left
      (nhdsWithin_mono 0 fun t ht => ne_of_lt ht)
  refine (hsub.neg).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [abs_div, abs_of_neg (show t < (0:ℝ) from ht), div_neg, neg_neg]

/-- **The density: the jump in the normal derivative of `½|d|` across the interface is
`‖F' c‖ = |∇d(c)|`.**

This is the statement the co-area route was to produce, and it needs neither the divergence theorem
nor the co-area formula: `d = Re F` is differentiable at `c`, `d(c) = 0`, and `|·|` turns the single
derivative into two one-sided ones of opposite sign. -/
theorem normalJump_half_abs_sheetGap (hF : DifferentiableAt ℂ F c) (h : deriv F c ≠ 0)
    (h0 : (F c).re = 0) :
    ∃ Dr Dl : ℝ, Tendsto (fun t : ℝ => |sheetGap F c t| / 2 / t) (𝓝[>] 0) (𝓝 Dr) ∧
      Tendsto (fun t : ℝ => |sheetGap F c t| / 2 / t) (𝓝[<] 0) (𝓝 Dl) ∧
      Dr - Dl = ‖deriv F c‖ := by
  refine ⟨‖deriv F c‖ / 2, -(‖deriv F c‖ / 2), ?_, ?_, by ring⟩
  · have h1 := (tendsto_abs_sheetGap_div_right hF h h0).div_const 2
    refine h1.congr fun t => ?_
    ring
  · have h1 := (tendsto_abs_sheetGap_div_left hF h h0).div_const 2
    rw [neg_div] at h1
    refine h1.congr fun t => ?_
    ring

/-! ### The mean-value defect at a general interface

`ModelCharge.circleAverage_half_abs_linear` computes the defect for `d(w) = s·Re w`.  The same
computation at an arbitrary amplitude and phase is a rotation of the integration variable, and the
general analytic `d` then has the model's rate because its linearization is exactly such a `d`.
-/

/-- `|cos|` has period `2π`. -/
theorem periodic_abs_cos : Function.Periodic (fun θ : ℝ => |Real.cos θ|) (2 * π) := fun θ => by
  simp only [Real.cos_add_two_pi]

/-- The integral of `|cos (φ + ·)|` over a full period is `4`, whatever the phase. -/
theorem integral_abs_cos_shift (φ : ℝ) :
    (∫ θ in (0:ℝ)..(2 * π), |Real.cos (φ + θ)|) = 4 := by
  rw [intervalIntegral.integral_comp_add_left (fun u => |Real.cos u|) φ, add_zero,
    periodic_abs_cos.intervalIntegral_add_eq φ 0, zero_add, integral_abs_cos_two_pi]

/-- **The circle average of `|Re (a (w - c))|` is `(2/π)‖a‖|R|`.**  The linear model at an arbitrary
amplitude and phase: `a = ‖a‖ e^{i arg a}` turns the phase into a shift of the integration variable,
which a full period does not see. -/
theorem circleAverage_abs_re_linear (a : ℂ) (c : ℂ) (R : ℝ) :
    circleAverage (fun w : ℂ => |(a * (w - c)).re|) c R = 2 / π * ‖a‖ * |R| := by
  have hval : ∀ θ : ℝ, (a * (circleMap c R θ - c)).re = ‖a‖ * R * Real.cos (arg a + θ) := by
    intro θ
    have h1 : circleMap c R θ - c = (R : ℂ) * Complex.exp (θ * I) := by
      simp [circleMap]
    have h2 : a * ((R : ℂ) * Complex.exp ((θ : ℂ) * I))
        = ((‖a‖ * R : ℝ) : ℂ) * Complex.exp (((arg a + θ : ℝ) : ℂ) * I) := by
      calc a * ((R : ℂ) * Complex.exp ((θ : ℂ) * I))
          = ((‖a‖ : ℂ) * Complex.exp (((arg a : ℝ) : ℂ) * I)) *
              ((R : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
            rw [Complex.norm_mul_exp_arg_mul_I]
        _ = ((‖a‖ * R : ℝ) : ℂ) * Complex.exp (((arg a + θ : ℝ) : ℂ) * I) := by
            push_cast
            rw [add_mul, Complex.exp_add]
            ring
    rw [h1, h2, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hint : (∫ θ in (0:ℝ)..(2 * π), |(a * (circleMap c R θ - c)).re|)
      = ‖a‖ * |R| * 4 := by
    have hcongr : (∫ θ in (0:ℝ)..(2 * π), |(a * (circleMap c R θ - c)).re|)
        = ∫ θ in (0:ℝ)..(2 * π), (‖a‖ * |R|) * |Real.cos (arg a + θ)| := by
      refine intervalIntegral.integral_congr fun θ _ => ?_
      rw [hval θ, abs_mul, abs_mul, abs_of_nonneg (norm_nonneg a)]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_abs_cos_shift]
  rw [circleAverage_def, smul_eq_mul, hint]
  have hπ : π ≠ 0 := Real.pi_ne_zero
  field_simp
  ring


/-- **The general Morse interface carries the linear model's rate.**  If `d = Re F` vanishes at `c`
and `F` is differentiable there, the circle average of `|d|` about `c` is
`(2/π)‖F'(c)‖ R + o(R)`.

So the mean-value defect of `½|d|` is `(‖F'(c)‖/π)R + o(R)`: linear in `R`, with the constant `1/π`
and the amplitude `|∇d(c)|`.  `ModelCharge.circleAverage_half_abs_linear` is the special case
`F(w) = s·w`, and this says the constant there was not an artifact of linearity.

The proof is Taylor's theorem to first order against `circleAverage_abs_re_linear`: on the circle of
radius `R` the difference of the two integrands is at most `ε R`, and a circle average of a function
bounded by `εR` is bounded by `εR`.  No divergence theorem and no co-area formula enters. -/
theorem tendsto_circleAverage_abs_re_div {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcont : ContinuousOn F (closedBall c r₀)) (hd : DifferentiableAt ℂ F c)
    (h0 : (F c).re = 0) :
    Tendsto (fun R : ℝ => circleAverage (fun w : ℂ => |(F w).re|) c R / R) (𝓝[>] 0)
      (𝓝 (2 / π * ‖deriv F c‖)) := by
  have hπ : (0 : ℝ) < π := Real.pi_pos
  set a : ℂ := deriv F c with ha
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  -- the first-order estimate
  have hlittle : ∀ᶠ z in 𝓝 c, ‖F z - F c - (z - c) * a‖ ≤ (ε / 2) * ‖z - c‖ := by
    have h := (hd.hasDerivAt).isLittleO
    simpa [smul_eq_mul] using h.def hε2
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := Metric.eventually_nhds_iff.mp hlittle
  refine ⟨min (r₀ / 2) (δ₀ / 2), by positivity, ?_⟩
  intro R hRmem hRdist
  have hR : 0 < R := hRmem
  have hRlt : R < min (r₀ / 2) (δ₀ / 2) := by
    rwa [Real.dist_eq, sub_zero, abs_of_pos hR] at hRdist
  have hRr₀ : R < r₀ := by
    have h := min_le_left (r₀ / 2) (δ₀ / 2)
    linarith
  have hRδ₀ : R < δ₀ := by
    have h := min_le_right (r₀ / 2) (δ₀ / 2)
    linarith
  have habsR : |R| = R := abs_of_pos hR
  -- the two integrands, and the sphere they are compared on
  have hsub : sphere c |R| ⊆ closedBall c r₀ := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    rw [mem_closedBall, dist_eq_norm, hz, habsR]
    exact hRr₀.le
  have hgc : ContinuousOn (fun w : ℂ => |(F w).re|) (sphere c |R|) :=
    (Complex.continuous_re.abs).comp_continuousOn (hcont.mono hsub)
  have hgi : CircleIntegrable (fun w : ℂ => |(F w).re|) c R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    rwa [habsR] at hgc
  have hhi : CircleIntegrable (fun w : ℂ => |(a * (w - c)).re|) c R :=
    ContinuousOn.circleIntegrable hR.le
      (((Complex.continuous_re.abs).comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
  -- the pointwise bound on the circle
  have hpt : ∀ z ∈ sphere c |R|, |(|(F z).re| - |(a * (z - c)).re|)| ≤ (ε / 2) * R := by
    intro z hz
    have hznorm : ‖z - c‖ = R := by
      rw [mem_sphere_iff_norm] at hz; rw [hz, habsR]
    have hzd : dist z c < δ₀ := by
      rw [dist_eq_norm, hznorm]; exact hRδ₀
    have hbd := hδ₀le (y := z) hzd
    rw [hznorm] at hbd
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    have hre : (F z).re - (a * (z - c)).re = (F z - F c - (z - c) * a).re := by
      simp only [Complex.sub_re, Complex.mul_re]
      rw [h0]
      ring
    rw [hre]
    exact (Complex.abs_re_le_norm _).trans hbd
  -- the difference of the averages
  have hkey : |circleAverage (fun w : ℂ => |(F w).re|) c R
      - circleAverage (fun w : ℂ => |(a * (w - c)).re|) c R| ≤ (ε / 2) * R := by
    rw [← circleAverage_fun_sub hgi hhi]
    rw [abs_le]
    constructor
    · have h1 : circleAverage (fun w : ℂ => |(a * (w - c)).re| - |(F w).re|) c R
          ≤ (ε / 2) * R := by
        refine circleAverage_mono_on_of_le_circle (CircleIntegrable.fun_sub hhi hgi) fun z hz => ?_
        have := hpt z hz
        rw [abs_le] at this
        linarith [this.1]
      have h2 : circleAverage (fun w : ℂ => |(a * (w - c)).re| - |(F w).re|) c R
          = -circleAverage (fun w : ℂ => |(F w).re| - |(a * (w - c)).re|) c R := by
        rw [circleAverage_fun_sub hhi hgi, circleAverage_fun_sub hgi hhi]
        ring
      rw [h2] at h1
      linarith
    · refine circleAverage_mono_on_of_le_circle (CircleIntegrable.fun_sub hgi hhi) fun z hz => ?_
      have := hpt z hz
      rw [abs_le] at this
      linarith [this.2]
  -- conclude
  rw [circleAverage_abs_re_linear a c R, habsR] at hkey
  have hπ' : π ≠ 0 := ne_of_gt hπ
  have hdiv : circleAverage (fun w : ℂ => |(F w).re|) c R / R - 2 / π * ‖a‖
      = (circleAverage (fun w : ℂ => |(F w).re|) c R - 2 / π * ‖a‖ * R) / R := by
    field_simp
  rw [Real.dist_eq, hdiv, abs_div, abs_of_pos hR, div_lt_iff₀ hR]
  calc |circleAverage (fun w : ℂ => |(F w).re|) c R - 2 / π * ‖a‖ * R| ≤ (ε / 2) * R := hkey
    _ < ε * R := by nlinarith

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.normalJump_half_abs_sheetGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalJump_half_abs_sheetGap

/-- info: 'EdreiClass.circleAverage_abs_re_linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms circleAverage_abs_re_linear

/-- info: 'EdreiClass.tendsto_circleAverage_abs_re_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tendsto_circleAverage_abs_re_div

end EdreiClass
