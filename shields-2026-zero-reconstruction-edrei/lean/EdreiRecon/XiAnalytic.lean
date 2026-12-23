/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.Stability
import EdreiRecon.XiTransform
import EdreiRecon.SymbolCoefficients
import EdreiRecon.WeakLimit

/-!
# The analytic layer of `eq:Xi-mu`

`XiTransform` proves `thm:reconstruction` as an identity of *formal* power series in a moment
sequence `m`, over an arbitrary commutative `ℚ`-algebra, with `m` unconstrained.  The paper
states the theorem for an actual probability measure on `[0,1]`, defining

  `Ξ_μ(w) = w·exp{-∫ log(1-wp) dμ(p)}`,   `|w| < 1`,

an analytic function.  This module supplies the bridge: for a probability measure carried by
`[0,1]`, the analytic exponent and moment transform *are* the sums of the formal series
`XiTransform.lser` and `XiTransform.mser` at the measure's own moment sequence.

The kernels are `Stability`'s: `logKernel w p = -log(1-wp)` with `logExp ν w = ∫ logKernel w p dν`
its integral, and `dlogKernel w p = p/(1-wp)` with `dlogExp` likewise.  `Stability` needs them
only on the disk `‖w‖ ≤ 1/6`, where its Lipschitz constants are sharp; everything here holds on
the whole disk `‖w‖ < 1`, which is the domain `eq:Xi-mu` is stated on.

* `hasSum_momentMeas_momExp`: `∫ dν(p)/(1-wp) = Σ_ℓ m_ℓ w^ℓ`, the `M_ν` of `eq:M-transform`.
* `hasSum_momentMeas_logExp`: `-∫ log(1-wp) dν(p) = Σ_{ℓ≥1} m_ℓ w^ℓ/ℓ`, the `L_ν` of
  `eq:Xi-mu`.
* `hasSum_momentMeas_dlogExp`: `∫ p dν(p)/(1-wp) = Σ_{ℓ≥1} m_ℓ w^{ℓ-1}`, its derivative.
* `mul_dlogExp_eq_momExp_sub_one`: `w·L_ν'(w) = M_ν(w) - 1`, the analytic counterpart of
  `XiTransform.X_mul_derivative_lser`, which is the engine of `thm:reconstruction`.

Each of the three is one application of dominated convergence for series against the constant
bound `‖w‖^ℓ`, which a probability measure integrates to `(1-‖w‖)^{-1}`.

`isGenFun_coeff_lser` and `isGenFun_coeff_mser` state the bridge in the `IsGenFun` form
`SymbolCoefficients` uses, so the formal series of `XiTransform` and the analytic functions of
`eq:Xi-mu` are the same object seen twice.  `XiFun` is `eq:Xi-mu` itself, and `XiFun_eq_paper`
records that it is the paper's formula rather than a rearrangement of it.

Sorry-free.
-/

namespace EdreiRecon

open MeasureTheory Set

/-! ## Moments of a measure carried by the unit interval -/

section Moments

variable {ν : Measure ℝ}

/-- The moment sequence `m_ℓ = ∫ p^ℓ dν(p)` of `eq:moments`. -/
noncomputable def momentMeas (ν : Measure ℝ) (l : ℕ) : ℝ := ∫ p, p ^ l ∂ν

theorem integrable_pow_of_carried [IsFiniteMeasure ν]
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (l : ℕ) : Integrable (fun p : ℝ => p ^ l) ν := by
  refine ⟨(continuous_pow l).aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) ?_⟩
  filter_upwards [hν] with p hp
  rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hp.1]
  exact pow_le_one₀ hp.1 hp.2

theorem momentMeas_nonneg (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (l : ℕ) : 0 ≤ momentMeas ν l := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hν] with p hp
  exact pow_nonneg hp.1 l

theorem momentMeas_le_one [IsProbabilityMeasure ν] (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (l : ℕ) :
    momentMeas ν l ≤ 1 := by
  have h : momentMeas ν l ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν := by
    refine integral_mono_ae (integrable_pow_of_carried hν l) (integrable_const 1) ?_
    filter_upwards [hν] with p hp
    exact pow_le_one₀ hp.1 hp.2
  simpa using h

@[simp] theorem momentMeas_zero [IsProbabilityMeasure ν] : momentMeas ν 0 = 1 := by
  simp [momentMeas]

end Moments

/-! ## The moment transform and the exponent as sums of the moment series -/

section Series

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {w : ℂ}

/-- `M_ν(w) = ∫ dν(p)/(1-wp)` of `eq:M-transform`. -/
noncomputable def momExp (ν : Measure ℝ) (w : ℂ) : ℂ := ∫ p, (1 - w * (p : ℂ))⁻¹ ∂ν

theorem norm_mul_ofReal_lt_one (hw : ‖w‖ < 1) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ‖w * (p : ℂ)‖ < 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1]
  calc ‖w‖ * p ≤ ‖w‖ * 1 := by
        exact mul_le_mul_of_nonneg_left hp.2 (norm_nonneg w)
    _ = ‖w‖ := mul_one _
    _ < 1 := hw

/-- The moment as the integral of the complexified power. -/
theorem integral_ofReal_pow (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (l : ℕ) :
    (∫ p, ((p : ℂ)) ^ l ∂ν) = ((momentMeas ν l : ℝ) : ℂ) := by
  have h := Complex.ofRealCLM.integral_comp_comm (integrable_pow_of_carried hν l)
  simpa [momentMeas] using h

/-- **`eq:M-transform`.**  The moment transform is the sum of the moment series. -/
theorem hasSum_momentMeas_momExp (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    HasSum (fun l : ℕ => ((momentMeas ν l : ℝ) : ℂ) * w ^ l) (momExp ν w) := by
  have key : HasSum (fun l : ℕ => ∫ p, (w * (p : ℂ)) ^ l ∂ν) (∫ p, (1 - w * (p : ℂ))⁻¹ ∂ν) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun l (_ : ℝ) => ‖w‖ ^ l) (fun l => ?_) (fun l => ?_) ?_ ?_ ?_
    · exact ((continuous_const.mul Complex.continuous_ofReal).pow l).aestronglyMeasurable
    · filter_upwards [hν] with p hp
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_mul_ofReal_le hp) l
    · exact Filter.Eventually.of_forall fun _ =>
        summable_geometric_of_lt_one (norm_nonneg w) hw
    · simp [tsum_geometric_of_lt_one (norm_nonneg w) hw]
    · filter_upwards [hν] with p hp
      exact hasSum_geometric_of_norm_lt_one (norm_mul_ofReal_lt_one hw hp)
  have hterm : ∀ l : ℕ, (∫ p, (w * (p : ℂ)) ^ l ∂ν) = ((momentMeas ν l : ℝ) : ℂ) * w ^ l := by
    intro l
    rw [show (fun p : ℝ => (w * (p : ℂ)) ^ l) = fun p : ℝ => w ^ l * ((p : ℂ)) ^ l from
      funext fun p => by rw [mul_pow], integral_const_mul, integral_ofReal_pow hν]
    ring
  rw [momExp]
  simpa only [hterm] using key

/-- **The exponent of `eq:Xi-mu` as a series.**  `-∫ log(1-wp) dν = Σ_{ℓ≥1} m_ℓ w^ℓ/ℓ`. -/
theorem hasSum_momentMeas_logExp (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    HasSum (fun l : ℕ => ((momentMeas ν (l + 1) : ℝ) : ℂ) * w ^ (l + 1) / ((l : ℂ) + 1))
      (logExp ν w) := by
  have key : HasSum (fun l : ℕ => ∫ p, (w * (p : ℂ)) ^ (l + 1) / ((l : ℂ) + 1) ∂ν)
      (∫ p, logKernel w p ∂ν) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun l (_ : ℝ) => ‖w‖ ^ (l + 1)) (fun l => ?_) (fun l => ?_) ?_ ?_ ?_
    · exact ((((continuous_const.mul Complex.continuous_ofReal).pow (l + 1)).div_const
        ((l : ℂ) + 1))).aestronglyMeasurable
    · filter_upwards [hν] with p hp
      have hden : (1 : ℝ) ≤ ‖((l : ℂ) + 1)‖ := by
        rw [show ((l : ℂ) + 1) = ((l + 1 : ℕ) : ℂ) from by push_cast; ring,
          Complex.norm_natCast]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero l)
      rw [norm_div, norm_pow]
      calc ‖w * (p : ℂ)‖ ^ (l + 1) / ‖((l : ℂ) + 1)‖
          ≤ ‖w * (p : ℂ)‖ ^ (l + 1) / 1 := by
            refine div_le_div_of_nonneg_left (by positivity) one_pos hden
        _ = ‖w * (p : ℂ)‖ ^ (l + 1) := by rw [div_one]
        _ ≤ ‖w‖ ^ (l + 1) := pow_le_pow_left₀ (norm_nonneg _) (norm_mul_ofReal_le hp) _
    · exact Filter.Eventually.of_forall fun _ =>
        ((summable_geometric_of_lt_one (norm_nonneg w) hw).comp_injective
          (add_left_injective 1))
    · exact integrable_const _
    · filter_upwards [hν] with p hp
      simpa [logKernel] using
        Complex.hasSum_taylorSeries_neg_log' (norm_mul_ofReal_lt_one hw hp)
  have hterm : ∀ l : ℕ, (∫ p, (w * (p : ℂ)) ^ (l + 1) / ((l : ℂ) + 1) ∂ν)
      = ((momentMeas ν (l + 1) : ℝ) : ℂ) * w ^ (l + 1) / ((l : ℂ) + 1) := by
    intro l
    rw [show (fun p : ℝ => (w * (p : ℂ)) ^ (l + 1) / ((l : ℂ) + 1))
        = fun p : ℝ => (w ^ (l + 1) / ((l : ℂ) + 1)) * ((p : ℂ)) ^ (l + 1) from
      funext fun p => by rw [mul_pow]; ring,
      integral_const_mul, integral_ofReal_pow hν]
    ring
  rw [logExp]
  simpa only [hterm] using key

/-- **The derivative of the exponent as a series.** -/
theorem hasSum_momentMeas_dlogExp (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    HasSum (fun l : ℕ => ((momentMeas ν (l + 1) : ℝ) : ℂ) * w ^ l) (dlogExp ν w) := by
  have key : HasSum (fun l : ℕ => ∫ p, ((p : ℂ)) * (w * (p : ℂ)) ^ l ∂ν)
      (∫ p, dlogKernel w p ∂ν) := by
    refine MeasureTheory.hasSum_integral_of_dominated_convergence
      (fun l (_ : ℝ) => ‖w‖ ^ l) (fun l => ?_) (fun l => ?_) ?_ ?_ ?_
    · exact (Complex.continuous_ofReal.mul
        ((continuous_const.mul Complex.continuous_ofReal).pow l)).aestronglyMeasurable
    · filter_upwards [hν] with p hp
      rw [norm_mul, norm_pow]
      have h1 : ‖((p : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp.1]; exact hp.2
      calc ‖((p : ℝ) : ℂ)‖ * ‖w * (p : ℂ)‖ ^ l
          ≤ 1 * ‖w‖ ^ l := by
            refine mul_le_mul h1 (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_ofReal_le hp) l)
              (by positivity) zero_le_one
        _ = ‖w‖ ^ l := one_mul _
    · exact Filter.Eventually.of_forall fun _ =>
        summable_geometric_of_lt_one (norm_nonneg w) hw
    · simp [tsum_geometric_of_lt_one (norm_nonneg w) hw]
    · filter_upwards [hν] with p hp
      have hgeom := (hasSum_geometric_of_norm_lt_one
        (norm_mul_ofReal_lt_one hw hp)).mul_left ((p : ℝ) : ℂ)
      rw [dlogKernel, div_eq_mul_inv]
      exact hgeom
  have hterm : ∀ l : ℕ, (∫ p, ((p : ℂ)) * (w * (p : ℂ)) ^ l ∂ν)
      = ((momentMeas ν (l + 1) : ℝ) : ℂ) * w ^ l := by
    intro l
    rw [show (fun p : ℝ => ((p : ℂ)) * (w * (p : ℂ)) ^ l)
        = fun p : ℝ => w ^ l * ((p : ℂ)) ^ (l + 1) from
      funext fun p => by rw [mul_pow]; ring,
      integral_const_mul, integral_ofReal_pow hν]
    ring
  rw [dlogExp]
  simpa only [hterm] using key

/-- **`w·L_ν'(w) = M_ν(w) - 1`**, the analytic counterpart of
`XiTransform.X_mul_derivative_lser` at `m_0 = 1`.  It is the engine of `thm:reconstruction`, and
here it is read off the two series rather than from the formal identity. -/
theorem mul_dlogExp_eq_momExp_sub_one (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    w * dlogExp ν w = momExp ν w - 1 := by
  have h1 := (hasSum_momentMeas_dlogExp hν hw).mul_left w
  have h2 := hasSum_momentMeas_momExp hν hw
  have h3 : HasSum (fun l : ℕ => ((momentMeas ν (l + 1) : ℝ) : ℂ) * w ^ (l + 1))
      (momExp ν w - 1) := by
    have h5 := (hasSum_nat_add_iff' 1).mpr h2
    rw [show ∑ i ∈ Finset.range 1, ((momentMeas ν i : ℝ) : ℂ) * w ^ i = 1 from by
      simp [momentMeas_zero]] at h5
    exact h5
  have h4 : (fun l : ℕ => w * (((momentMeas ν (l + 1) : ℝ) : ℂ) * w ^ l))
      = fun l : ℕ => ((momentMeas ν (l + 1) : ℝ) : ℂ) * w ^ (l + 1) :=
    funext fun l => by ring
  rw [h4] at h1
  exact h1.unique h3

/-! ## `eq:Xi-mu` -/

/-- `Ξ_ν` of `eq:Xi-mu`, as a function on the open unit disk. -/
noncomputable def XiFun (ν : Measure ℝ) (w : ℂ) : ℂ := w * Complex.exp (logExp ν w)

/-- `XiFun` is the paper's formula, not a rearrangement of it. -/
theorem XiFun_eq_paper (ν : Measure ℝ) (w : ℂ) :
    XiFun ν w = w * Complex.exp (-∫ p, Complex.log (1 - w * (p : ℂ)) ∂ν) := by
  rw [XiFun, logExp]
  congr 2
  rw [← integral_neg]
  rfl

/-- `Ξ_ν` as the exponential of the moment series: the analytic content of `eq:Xi-mu` over the
formal `XiTransform.xi`. -/
theorem XiFun_eq_exp_tsum (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    XiFun ν w
      = w * Complex.exp (∑' l : ℕ, ((momentMeas ν (l + 1) : ℝ) : ℂ) * w ^ (l + 1)
          / ((l : ℂ) + 1)) := by
  rw [XiFun, (hasSum_momentMeas_logExp hν hw).tsum_eq]

end Series

/-! ## The formal series of `XiTransform` and these functions are one object -/

section GenFun

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {w : ℂ}

theorem summable_momentMeas_mul_pow (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    Summable fun l : ℕ => momentMeas ν l * ‖w‖ ^ l := by
  refine Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_)
    (summable_geometric_of_lt_one (norm_nonneg w) hw)
  · exact mul_nonneg (momentMeas_nonneg hν l) (pow_nonneg (norm_nonneg w) l)
  · calc momentMeas ν l * ‖w‖ ^ l ≤ 1 * ‖w‖ ^ l :=
          mul_le_mul_of_nonneg_right (momentMeas_le_one hν l) (pow_nonneg (norm_nonneg w) l)
      _ = ‖w‖ ^ l := one_mul _

omit [IsProbabilityMeasure ν] in
theorem coeff_lser_momentMeas (l : ℕ) : PowerSeries.coeff l (lser (momentMeas ν))
    = if l = 0 then 0 else (l : ℝ)⁻¹ * momentMeas ν l := by
  rw [coeff_lser]
  split
  · rfl
  · congr 1
    simp

omit [IsProbabilityMeasure ν] in
theorem coeff_lser_momentMeas_nonneg (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (l : ℕ) :
    0 ≤ PowerSeries.coeff l (lser (momentMeas ν)) := by
  rw [coeff_lser_momentMeas]
  split
  · exact le_rfl
  · exact mul_nonneg (by positivity) (momentMeas_nonneg hν l)

omit [IsProbabilityMeasure ν] in
theorem coeff_lser_momentMeas_le (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (l : ℕ) :
    PowerSeries.coeff l (lser (momentMeas ν)) ≤ momentMeas ν l := by
  rw [coeff_lser_momentMeas]
  split
  · exact momentMeas_nonneg hν l
  · rename_i hl
    have hl1 : (1 : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hl
    calc (l : ℝ)⁻¹ * momentMeas ν l ≤ 1 * momentMeas ν l :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hl1) (momentMeas_nonneg hν l)
      _ = momentMeas ν l := one_mul _

/-- **`mser` at the measure's moments has `M_ν` as its generating function.** -/
theorem isGenFun_coeff_mser (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    IsGenFun (fun l => PowerSeries.coeff l (mser (momentMeas ν))) w (momExp ν w) where
  nonneg l := by simpa using momentMeas_nonneg hν l
  summable := by simpa using summable_momentMeas_mul_pow hν hw
  hasSum := by simpa using hasSum_momentMeas_momExp hν hw

/-- **`lser` at the measure's moments has `L_ν` as its generating function.**  This is the bridge
`thm:reconstruction` needs: the formal exponent of `XiTransform` and the integral of `eq:Xi-mu`
are the same object, so the formal identities apply to an actual measure on `[0,1]`. -/
theorem isGenFun_coeff_lser (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1) :
    IsGenFun (fun l => PowerSeries.coeff l (lser (momentMeas ν))) w (logExp ν w) where
  nonneg := coeff_lser_momentMeas_nonneg hν
  summable := by
    refine Summable.of_nonneg_of_le (fun l => ?_) (fun l => ?_)
      (summable_momentMeas_mul_pow hν hw)
    · exact mul_nonneg (coeff_lser_momentMeas_nonneg hν l) (pow_nonneg (norm_nonneg w) l)
    · exact mul_le_mul_of_nonneg_right (coeff_lser_momentMeas_le hν l)
        (pow_nonneg (norm_nonneg w) l)
  hasSum := by
    have h := hasSum_momentMeas_logExp hν hw
    rw [← hasSum_nat_add_iff' 1]
    have hzero : ∑ i ∈ Finset.range 1,
        ((PowerSeries.coeff i (lser (momentMeas ν)) : ℝ) : ℂ) * w ^ i = 0 := by
      simp
    rw [hzero, sub_zero]
    have hfun : (fun n : ℕ =>
          ((PowerSeries.coeff (n + 1) (lser (momentMeas ν)) : ℝ) : ℂ) * w ^ (n + 1))
        = fun n : ℕ => ((momentMeas ν (n + 1) : ℝ) : ℂ) * w ^ (n + 1) / ((n : ℂ) + 1) := by
      funext n
      rw [coeff_lser_momentMeas, ite_eq_right (Nat.succ_ne_zero n)]
      have hne : ((n : ℂ) + 1) ≠ 0 := by
        have : ((n : ℂ) + 1) = ((n + 1 : ℕ) : ℂ) := by push_cast; ring
        rw [this]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast
      field_simp
    rw [hfun]
    exact h

end GenFun

/-! ## The moment sequence as the dictionary between the two layers -/

section Dictionary

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {w : ℂ}

/-- Equal moments give the same moment transform, hence the same exponent and the same `Ξ`.
This is the direction of `eq:rigidity-equivalence` that needs no analytic uniqueness: the
formal theorems of `XiTransform` are stated in the moment sequence, and the moment sequence is
what a measure hands them. -/
theorem momExp_eq_of_momentMeas_eq (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1)
    (h : ∀ l, momentMeas μ l = momentMeas ν l) : momExp μ w = momExp ν w := by
  refine (hasSum_momentMeas_momExp hμ hw).unique ?_
  have hfun : (fun l : ℕ => ((momentMeas μ l : ℝ) : ℂ) * w ^ l)
      = fun l : ℕ => ((momentMeas ν l : ℝ) : ℂ) * w ^ l :=
    funext fun l => by rw [h l]
  rw [hfun]
  exact hasSum_momentMeas_momExp hν hw

theorem logExp_eq_of_momentMeas_eq (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1)
    (h : ∀ l, momentMeas μ l = momentMeas ν l) : logExp μ w = logExp ν w := by
  refine (hasSum_momentMeas_logExp hμ hw).unique ?_
  have hfun : (fun l : ℕ => ((momentMeas μ (l + 1) : ℝ) : ℂ) * w ^ (l + 1) / ((l : ℂ) + 1))
      = fun l : ℕ => ((momentMeas ν (l + 1) : ℝ) : ℂ) * w ^ (l + 1) / ((l : ℂ) + 1) :=
    funext fun l => by rw [h (l + 1)]
  rw [hfun]
  exact hasSum_momentMeas_logExp hν hw

theorem XiFun_eq_of_momentMeas_eq (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) (hw : ‖w‖ < 1)
    (h : ∀ l, momentMeas μ l = momentMeas ν l) : XiFun μ w = XiFun ν w := by
  rw [XiFun, XiFun, logExp_eq_of_momentMeas_eq hμ hν hw h]

/-- **Hausdorff determinacy in the moment-sequence dictionary.**  Two probability measures on
`[0,1]` with the same `momentMeas` are equal -- `WeakLimit.eq_of_forall_moment_eq` restated in the
sequence `XiTransform` consumes, which is what makes `eq:rigidity-equivalence` a statement about
measures rather than about sequences. -/
theorem eq_of_momentMeas_eq {μ ν : ProbabilityMeasure ℝ}
    (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂(ν : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (h : ∀ l, momentMeas (μ : Measure ℝ) l = momentMeas (ν : Measure ℝ) l) : μ = ν :=
  eq_of_forall_moment_eq hμ hν h

end Dictionary

/-! ## `eq:rigidity-equivalence`: the transform determines the measure

`eq_of_momentMeas_eq` is the direction that needs nothing analytic.  The converse -- that the
transform pins the moments, hence the measure -- is a coefficient extraction, and it comes off
Mathlib's uniqueness of a one-dimensional power series expansion.  Half the disk is enough:
`HasFPowerSeriesAt` asks only for *some* positive radius, so the bound `|m_ℓ| ≤ 1` at `r = 1/2`
does the whole of the radius estimate. -/

section Determinacy

open FormalMultilinearSeries

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- `‖w‖ < 1` from membership in the half-radius edistance ball, the form
`HasFPowerSeriesOnBall` states its sum condition on. -/
private theorem norm_lt_one_of_mem_eball {y : ℂ} (hy : y ∈ Metric.eball (0 : ℂ) (1 / 2)) :
    ‖y‖ < 1 := by
  simp only [Metric.mem_eball, edist_zero_right] at hy
  have h1 : ‖y‖ₑ < 1 := lt_of_lt_of_le hy (by norm_num)
  rw [← ofReal_norm, show (1 : ENNReal) = ENNReal.ofReal 1 by simp,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg y)] at h1
  exact h1

/-- The moment transform is analytic at the origin, with the moments as its Taylor
coefficients. -/
theorem hasFPowerSeriesAt_momExp (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) :
    HasFPowerSeriesAt (momExp ν) (ofScalars ℂ fun l => ((momentMeas ν l : ℝ) : ℂ)) 0 := by
  refine ⟨1 / 2, { r_le := ?_, r_pos := by norm_num, hasSum := ?_ }⟩
  · refine le_trans (le_of_eq ?_) (le_radius_of_bound _ 1 (r := 1 / 2) fun n => ?_)
    · norm_num
    · rw [ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (momentMeas_nonneg hν n)]
      calc momentMeas ν n * ((1 : ℝ) / 2) ^ n ≤ 1 * 1 := by
            refine mul_le_mul (momentMeas_le_one hν n) (pow_le_one₀ (by norm_num) (by norm_num))
              (by positivity) zero_le_one
        _ = 1 := one_mul _
  · intro y hy
    have h := hasSum_momentMeas_momExp hν (norm_lt_one_of_mem_eball hy)
    simpa [ofScalars_apply_eq, smul_eq_mul, mul_comm] using h

/-- The exponent of `eq:Xi-mu` is analytic at the origin, with the coefficients of `lser`. -/
theorem hasFPowerSeriesAt_logExp (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) :
    HasFPowerSeriesAt (logExp ν)
      (ofScalars ℂ fun l => ((PowerSeries.coeff l (lser (momentMeas ν)) : ℝ) : ℂ)) 0 := by
  refine ⟨1 / 2, { r_le := ?_, r_pos := by norm_num, hasSum := ?_ }⟩
  · refine le_trans (le_of_eq ?_) (le_radius_of_bound _ 1 (r := 1 / 2) fun n => ?_)
    · norm_num
    · rw [ofScalars_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (coeff_lser_momentMeas_nonneg hν n)]
      calc PowerSeries.coeff n (lser (momentMeas ν)) * ((1 : ℝ) / 2) ^ n ≤ 1 * 1 := by
            refine mul_le_mul (le_trans (coeff_lser_momentMeas_le hν n)
              (momentMeas_le_one hν n)) (pow_le_one₀ (by norm_num) (by norm_num))
              (by positivity) zero_le_one
        _ = 1 := one_mul _
  · intro y hy
    have h := (isGenFun_coeff_lser hν (norm_lt_one_of_mem_eball hy)).hasSum
    simpa [ofScalars_apply_eq, smul_eq_mul, mul_comm] using h

/-- **The moment transform pins the moments.** -/
theorem momentMeas_eq_of_momExp_eventuallyEq (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1)
    (h : ∀ᶠ w in nhds (0 : ℂ), momExp μ w = momExp ν w) (l : ℕ) :
    momentMeas μ l = momentMeas ν l := by
  have hser := (hasFPowerSeriesAt_momExp hμ).eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_momExp hν) h
  have hl := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff l) hser
  simp only [coeff_ofScalars] at hl
  exact_mod_cast hl

/-- **The exponent pins the moments.**  `lser`'s zeroth coefficient carries no information, and
none is needed: `m_0 = 1` for every probability measure. -/
theorem momentMeas_eq_of_logExp_eventuallyEq (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1)
    (h : ∀ᶠ w in nhds (0 : ℂ), logExp μ w = logExp ν w) (l : ℕ) :
    momentMeas μ l = momentMeas ν l := by
  have hser := (hasFPowerSeriesAt_logExp hμ).eq_formalMultilinearSeries_of_eventually
    (hasFPowerSeriesAt_logExp hν) h
  have hl : PowerSeries.coeff l (lser (momentMeas μ))
      = PowerSeries.coeff l (lser (momentMeas ν)) := by
    have h0 := congrArg (fun q : FormalMultilinearSeries ℂ ℂ ℂ => q.coeff l) hser
    simp only [coeff_ofScalars] at h0
    exact_mod_cast h0
  rcases Nat.eq_zero_or_pos l with rfl | hlpos
  · rw [momentMeas_zero, momentMeas_zero]
  · rw [coeff_lser_momentMeas, coeff_lser_momentMeas,
      ite_eq_right (Nat.pos_iff_ne_zero.mp hlpos),
      ite_eq_right (Nat.pos_iff_ne_zero.mp hlpos)] at hl
    have hne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hlpos)
    field_simp at hl
    exact hl

@[simp] theorem logExp_zero (ν : Measure ℝ) : logExp ν 0 = 0 := by
  simp [logExp, logKernel]

theorem continuousAt_logExp (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) :
    ContinuousAt (logExp ν) 0 :=
  (hasDerivAt_logExp hν (by norm_num)).continuousAt

theorem eventually_norm_logExp_lt_one (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ w in nhds (0 : ℂ), ‖logExp ν w‖ < 1 := by
  have h1 : Filter.Tendsto (logExp ν) (nhds 0) (nhds (0 : ℂ)) := by
    simpa [logExp_zero] using (continuousAt_logExp hν).tendsto
  filter_upwards [h1 (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with w hw
  simpa [Metric.mem_ball, dist_zero_right] using hw

/-- **`Ξ_ν` determines the exponent near the origin.**  `Ξ_ν = w·exp L_ν`, and `exp` separates
the two exponents because `L_ν` is continuous at the origin and vanishes there, so both stay
inside a ball on which `exp` is injective -- the `2π` of `Complex.exp_eq_exp_iff_exists_int`
cannot be reached. -/
theorem logExp_eventuallyEq_of_XiFun_eventuallyEq (hμ : ∀ᵐ p ∂μ, p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂ν, p ∈ Icc (0 : ℝ) 1)
    (h : ∀ᶠ w in nhds (0 : ℂ), XiFun μ w = XiFun ν w) :
    ∀ᶠ w in nhds (0 : ℂ), logExp μ w = logExp ν w := by
  filter_upwards [h, eventually_norm_logExp_lt_one hμ, eventually_norm_logExp_lt_one hν]
    with w hw hwμ hwν
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  · rw [XiFun, XiFun] at hw
    have hexp : Complex.exp (logExp μ w) = Complex.exp (logExp ν w) := mul_left_cancel₀ hw0 hw
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hdiff : logExp μ w - logExp ν w = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      rw [hn]; ring
    have hlt : ‖logExp μ w - logExp ν w‖ < 2 :=
      calc ‖logExp μ w - logExp ν w‖ ≤ ‖logExp μ w‖ + ‖logExp ν w‖ := norm_sub_le _ _
        _ < 2 := by linarith
    rcases eq_or_ne n 0 with rfl | hnz
    · have hz : logExp μ w - logExp ν w = 0 := by simpa using hdiff
      exact sub_eq_zero.mp hz
    · exfalso
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        have : (1 : ℤ) ≤ |n| := Int.one_le_abs (by exact_mod_cast hnz)
        calc (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
          _ ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast this
          _ = |(n : ℝ)| := by push_cast [abs_of_nonneg]; simp
      have h2 : ‖logExp μ w - logExp ν w‖ = |(n : ℝ)| * (2 * Real.pi) := by
        rw [hdiff]
        simp [Complex.norm_intCast, abs_of_pos Real.pi_pos]
      have h3 : (2 : ℝ) * Real.pi ≤ |(n : ℝ)| * (2 * Real.pi) := by
        nlinarith [Real.pi_pos]
      nlinarith [Real.pi_gt_three]

end Determinacy

/-! ## `eq:rigidity-equivalence` at the level of measures -/

section Rigidity

variable {μ ν : ProbabilityMeasure ℝ}

/-- **The transform of `eq:Xi-mu` determines the measure.**  With `eq_of_momentMeas_eq` this is
`eq:rigidity-equivalence`'s injectivity, stated of measures rather than of moment sequences: two
probability measures on `[0,1]` whose `Ξ` agree near the origin are equal. -/
theorem eq_of_XiFun_eventuallyEq (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂(ν : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (h : ∀ᶠ w in nhds (0 : ℂ), XiFun (μ : Measure ℝ) w = XiFun (ν : Measure ℝ) w) : μ = ν :=
  eq_of_momentMeas_eq hμ hν
    (momentMeas_eq_of_logExp_eventuallyEq hμ hν
      (logExp_eventuallyEq_of_XiFun_eventuallyEq hμ hν h))

/-- The same for the moment transform. -/
theorem eq_of_momExp_eventuallyEq (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂(ν : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (h : ∀ᶠ w in nhds (0 : ℂ), momExp (μ : Measure ℝ) w = momExp (ν : Measure ℝ) w) : μ = ν :=
  eq_of_momentMeas_eq hμ hν (momentMeas_eq_of_momExp_eventuallyEq hμ hν h)

/-- **The map `ν ↦ Ξ_ν` is injective on the probability measures carried by `[0,1]`.**  This is
the measure-side half of `eq:rigidity-equivalence`; the symbol-side half, that two symbols with
the same `Ξ` differ by a dilation, is `XiTransform.rescale_eq_rescale_of_xi_eq`. -/
theorem XiFun_eventuallyEq_iff (hμ : ∀ᵐ p ∂(μ : Measure ℝ), p ∈ Icc (0 : ℝ) 1)
    (hν : ∀ᵐ p ∂(ν : Measure ℝ), p ∈ Icc (0 : ℝ) 1) :
    (∀ᶠ w in nhds (0 : ℂ), XiFun (μ : Measure ℝ) w = XiFun (ν : Measure ℝ) w) ↔ μ = ν := by
  refine ⟨eq_of_XiFun_eventuallyEq hμ hν, fun h => ?_⟩
  subst h
  exact Filter.Eventually.of_forall fun _ => rfl

end Rigidity


end EdreiRecon
