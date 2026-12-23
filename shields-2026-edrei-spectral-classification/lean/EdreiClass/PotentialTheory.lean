import EdreiClass.LogKernel
import EdreiClass.Increment
import Mathlib.Probability.Distributions.Cauchy
import Mathlib.MeasureTheory.Measure.ResolventTransform

/-!
# `prop:app-L1`, and the Sokhotski–Plemelj jump of the Cauchy–Stieltjes transform

Formalizes `shields-2026-edrei-spectral-classification.tex`, §8 «Exterior inverse-root envelopes
and Riesz measures» (`sec:riesz`, `thm:riesz`, `eq:weak-exterior`), the `cor:phase-density`
transform `eq:Gk` and its `subsec:riesz-phase` consequence, and Appendix A
(`prop:app-L1`, `eq:app-L1-limit`, `eq:app-laplacian-limit`).

Two obstructions recorded elsewhere as "Mathlib carries no potential theory" are measured here
and neither survives in the form recorded.

**`prop:app-L1` is proved for the objects `thm:riesz` applies it to.**  The paper's route to
`eq:app-L1-limit` is not a general theorem about subharmonic functions: monicity makes the
approximant `u_{n,k}` *equal* to the logarithmic potential of the empirical zero measure
`μ_{n,k}` (`EdreiClass.logPotential_empirical`), and `lem:app-log-kernel` then converts weak
convergence of the measures into `L¹_loc` convergence of the potentials
(`EdreiClass.tendsto_integral_abs_logPotential_empirical_sub`).  Weak convergence itself comes
from `EdreiClass.tendsto_empirical_of_tendsto_powerSum`, by Hausdorff moments.  Assembling those
three discharges *both* fields of `EdreiClass.Missing` at once
(`missing_of_tendsto_powerSum`), with `u` the normalized log-modulus of the monic rank-`k`
polynomial and the exterior potential taken to be the potential of the weak limit.  So the
`Missing` bundle is satisfiable by the real objects of `thm:riesz`, not only by the constant
families of `EdreiClass.missing_nonvacuous`, and the residual gap is not `L¹_loc` convergence
but the identification `eq:app-potential-off-R` of that limit potential with
`-log|𝔛_k(1/z)/a_k|`.

**The Sokhotski–Plemelj jump is constructible.**  Mathlib has no jump formula under that name,
but it carries the Poisson kernel of the upper half-plane — as the density
`ProbabilityTheory.cauchyPDFReal` of the Cauchy distribution, with its normalization — and
that is the whole content:

* `im_cauchyTransform_eq`: `Im G(x + iε) = -π · (P_ε * μ)(x)`, so `-(1/π) Im G(· + iε)` is the
  Poisson extension of `μ` (`poissonExtension`).
* `cauchyTransform_sub_reflect`: the two-sided jump
  `G(x + iε) - G(x - iε) = -2πi · (P_ε * μ)(x)`.
* `tendsto_integral_poissonExtension_mul`: **Stieltjes inversion**, the weak form of the jump
  formula — `∫ (P_ε * μ) φ → ∫ φ dμ` as `ε ↓ 0` for every bounded continuous `φ`.  Proved from
  the approximate-identity property of the Poisson kernel and Fubini, with no distribution
  theory.
* `eq_of_cauchyTransform_eq`: a probability measure on `[0,1]` is determined by its
  Cauchy–Stieltjes transform on the upper half-plane.  This is the step `prop:app-L1` calls
  "a compactly supported probability measure is determined by its Stieltjes transform".
* `integral_eq_integral_density`: the identification `subsec:riesz-phase` makes.  If the Poisson
  extensions converge pointwise under an integrable bound to `g`, then `g` is the density of
  `μ`.  In `cor:phase-density`, `g = -θ_k'/π`.

Mathlib also carries the Cauchy–Stieltjes transform itself, as
`MeasureTheory.resolventTransform` with `𝕜 = ℝ` and `A = ℂ`; `cauchyTransform` is its negative
(`cauchyTransform_eq_neg_resolventTransform`), which imports its analyticity off the support
free of charge (`analyticOn_cauchyTransform`).

**`eq:Gk` off the real axis needs no jump formula.**  `cor:phase-density` proves `eq:phase-law`
from Sokhotski–Plemelj and `eq:Gk` by differentiating the logarithmic potential; Appendix A
proves `eq:Gk` a second way, from `eq:app-stieltjes-limit`, the derivative half of
`thm:app-cluster`.  That second route is formalized here: the finite-`n` identity is
`cauchyTransform_empirical`, the counterpart of `EdreiClass.logPotential_empirical` for the
transform, and it passes to the limit because the Cauchy kernel is bounded and continuous on the
unit interval away from the real axis (`tendsto_cauchyTransform_of_tendsto`).  Assembling them,
`cauchy_eq_of_tendsto_logDeriv` derives `eq:Gk` at every `z` off the real axis from the cluster
estimate and the weak convergence.  So the field `StieltjesLaw.cauchy_eq` rests on an analytic
estimate on the approximants, not on potential theory.

What is still missing, and it is one statement rather than a subject area: the **boundary limit**
of `-(1/π) Im G(x + iε)` as `ε ↓ 0`.  `eq:Gk` writes `G` as `-d/dz log 𝔛_k(1/z)`, and reading
its boundary values off the phase `θ_k` is analytic continuation of the selected branch to the
band, not potential theory.  That single limit is isolated as the one field of
`PlemeljBoundary`; `plemeljBoundary_nonvacuous` exhibits a measure and a density satisfying it,
and `integral_eq_phase_density` derives the `cor:phase-density` identification from it.

Sorry-free.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace EdreiClass

/-! ## `prop:app-L1` for the empirical zero measures -/

/-- A finite family of *real* points is null in the plane, because it lies on the real axis.
This is the exceptional set of `logPotential_empirical`, where `u_{n,k}` takes the value `-∞`
and the potential identity is stated with the roots excluded. -/
theorem ae_ne_ofReal {m : ℕ} (ρ : Fin m → ℝ) : ∀ᵐ z : ℂ, ∀ j, z ≠ (ρ j : ℂ) := by
  filter_upwards [ae_im_ne 0] with z hz j h
  exact hz (by rw [h]; simp)

/-- `prop:app-L1` and `eq:app-laplacian-limit` for the objects of `thm:riesz`, with the exterior
potential taken to be the logarithmic potential of the weak limit.

Both fields of `Missing` are discharged from one hypothesis: convergence of the normalized power
sums of the rank-`k` zeros.  `l1_loc` is `eq:app-L1-limit` — monicity makes the approximant equal
to the potential of the empirical measure off its roots, and `lem:app-log-kernel` carries weak
convergence to `L¹_loc` convergence of the potentials.  `laplacian` is `eq:weak-exterior`, which
the Hausdorff moment route reaches without a distributional Laplacian at all.

What this does *not* supply is `eq:app-potential-off-R`, the identification of the limit
potential with `-log|𝔛_k(1/z)/a_k|`; that runs through `eq:Gk` and the boundary values of the
selected branch. -/
theorem missing_of_tendsto_powerSum {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ} {u : ℕ → ℂ → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hu : ∀ n, ∀ z : ℂ, (∀ j, z ≠ (ρ n j : ℂ)) →
      u n z = (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) :
    Missing u (logPotential (μ : Measure ℝ)) μs μ where
  l1_loc K hK := by
    have hcongr : ∀ n, (∫ z in K, |u n z - logPotential (μ : Measure ℝ) z|)
        = ∫ z in K, |logPotential (μs n : Measure ℝ) z - logPotential (μ : Measure ℝ) z| := by
      intro n
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [ae_ne_ofReal (ρ n)] with z hz
      rw [hu n z hz, hemp n, logPotential_empirical (ρ n) hz]
    simp only [hcongr]
    exact tendsto_integral_abs_logPotential_empirical_sub hemp hroot hμ hpow hK
  laplacian _ := tendsto_empirical_of_tendsto_powerSum hemp hroot hμ hpow

/-- `prop:app-L1` with the approximant written out, so that nothing about `u` is hypothesized:
`u_{n,k}` is literally the normalized log-modulus of the monic rank-`k` polynomial, and both
fields of `Missing` follow from convergence of the normalized power sums.  This is the form in
which `eq:app-L1-limit` and `eq:app-laplacian-limit` are discharged. -/
theorem missing_logPotential_of_tendsto_powerSum {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hpow : ∀ k : ℕ, Tendsto (fun n => (m n : ℝ)⁻¹ * ∑ j, ρ n j ^ k) atTop
      (𝓝 (∫ x, x ^ k ∂(μ : Measure ℝ)))) :
    Missing (fun n z => (m n : ℝ)⁻¹ * Real.log ‖∏ j, (z - (ρ n j : ℂ))‖)
      (logPotential (μ : Measure ℝ)) μs μ :=
  missing_of_tendsto_powerSum hemp hroot (fun _ _ _ => rfl) hμ hpow

namespace Increment

/-! ## Mathlib's own Cauchy–Stieltjes transform -/

/-- `cauchyTransform` is the negative of `MeasureTheory.resolventTransform` at `𝕜 = ℝ`, `A = ℂ`,
where Mathlib records the Stieltjes transform.  The two differ only in which of `z - p` and
`p - z` is inverted, so no integrability hypothesis is needed. -/
theorem cauchyTransform_eq_neg_resolventTransform (μ : Measure ℝ) (z : ℂ) :
    cauchyTransform μ z = -resolventTransform μ z := by
  rw [cauchyTransform, resolventTransform_apply, ← integral_neg]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change (z - (p : ℂ))⁻¹ = -resolvent z p
  unfold resolvent
  rw [Ring.inverse_eq_inv', Complex.coe_algebraMap,
    show (p : ℂ) - z = -(z - (p : ℂ)) by ring, inv_neg, neg_neg]

/-- The transform of a finite measure is holomorphic off the closed real support, imported from
`MeasureTheory.analyticOn_resolventTransform`.  `eq:Gk` asserts an identity between two
holomorphic functions on `Ω`, and this is the side of it that needs no input from the paper. -/
theorem analyticOn_cauchyTransform (μ : Measure ℝ) [IsFiniteMeasure μ] :
    AnalyticOn ℂ (cauchyTransform μ) ((algebraMap ℝ ℂ) '' μ.support)ᶜ := by
  have h : AnalyticOn ℂ (fun z => -resolventTransform μ z) ((algebraMap ℝ ℂ) '' μ.support)ᶜ :=
    (analyticOn_resolventTransform (μ := μ)).neg
  exact h.congr (fun z _ => (cauchyTransform_eq_neg_resolventTransform μ z))

/-! ## The Poisson kernel of the upper half-plane -/

/-- The Poisson kernel of the upper half-plane at height `ε`, centered at `p`:
`P_ε(x - p) = ε / (π ((x-p)² + ε²))`.  Mathlib carries it as the density of the Cauchy
distribution with location `p` and scale `ε`, which is where its normalization comes from. -/
noncomputable def poissonKernel (ε p x : ℝ) : ℝ :=
  ProbabilityTheory.cauchyPDFReal p ε.toNNReal x

theorem poissonKernel_apply {ε : ℝ} (hε : 0 ≤ ε) (p x : ℝ) :
    poissonKernel ε p x = ε / (Real.pi * ((x - p) ^ 2 + ε ^ 2)) := by
  rw [poissonKernel, ProbabilityTheory.cauchyPDFReal_def, Real.coe_toNNReal _ hε,
    div_eq_mul_inv, mul_inv]
  ring

/-- The kernel is symmetric in its center and its argument. -/
theorem poissonKernel_comm (ε p x : ℝ) : poissonKernel ε p x = poissonKernel ε x p := by
  simp only [poissonKernel, ProbabilityTheory.cauchyPDFReal_def]
  rw [show (x - p) ^ 2 = (p - x) ^ 2 by ring]

theorem poissonKernel_pos {ε : ℝ} (hε : 0 < ε) (p x : ℝ) : 0 < poissonKernel ε p x :=
  ProbabilityTheory.cauchyPDF_pos p (by simpa using hε) x

theorem poissonKernel_nonneg {ε : ℝ} (hε : 0 < ε) (p x : ℝ) : 0 ≤ poissonKernel ε p x :=
  (poissonKernel_pos hε p x).le

theorem continuous_poissonKernel {ε : ℝ} (hε : 0 < ε) (p : ℝ) :
    Continuous (poissonKernel ε p) := by
  have hden : ∀ x : ℝ, Real.pi * ((x - p) ^ 2 + ε ^ 2) ≠ 0 := fun x => by positivity
  simp only [funext fun x => poissonKernel_apply hε.le p x]
  exact continuous_const.div (by fun_prop) hden

/-- Joint continuity in center and argument, which is what Fubini needs. -/
theorem continuous_poissonKernel_uncurry {ε : ℝ} (hε : 0 < ε) :
    Continuous fun q : ℝ × ℝ => poissonKernel ε q.1 q.2 := by
  have hden : ∀ q : ℝ × ℝ, Real.pi * ((q.2 - q.1) ^ 2 + ε ^ 2) ≠ 0 := fun q => by positivity
  simp only [funext fun q : ℝ × ℝ => poissonKernel_apply hε.le q.1 q.2]
  exact continuous_const.div (by fun_prop) hden

theorem integrable_poissonKernel {ε : ℝ} (p : ℝ) : Integrable (poissonKernel ε p) :=
  ProbabilityTheory.integrable_cauchyPDFReal p

theorem integral_poissonKernel {ε : ℝ} (hε : 0 < ε) (p : ℝ) : ∫ x, poissonKernel ε p x = 1 :=
  ProbabilityTheory.integral_cauchyPDFReal_eq_one p (by simpa using hε)

/-- Continuity in the center, which is what an integral against the measure needs. -/
theorem continuous_poissonKernel_left {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    Continuous fun p => poissonKernel ε p x := by
  have hfun : (fun p => poissonKernel ε p x) = poissonKernel ε x :=
    funext fun p => poissonKernel_comm ε p x
  rw [hfun]
  exact continuous_poissonKernel hε x

/-- Against a finite measure the kernel is bounded, hence integrable in its center. -/
theorem integrable_poissonKernel_measure {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
    (x : ℝ) : Integrable (fun p => poissonKernel ε p x) μ := by
  refine Integrable.mono' (integrable_const (Real.pi * ε)⁻¹)
    (continuous_poissonKernel_left hε x).aestronglyMeasurable (.of_forall fun p => ?_)
  have hsq : (0 : ℝ) < (x - p) ^ 2 + ε ^ 2 := by
    have h1 := sq_nonneg (x - p); have h2 := pow_pos hε 2; linarith
  have hden : (0 : ℝ) < Real.pi * ((x - p) ^ 2 + ε ^ 2) := mul_pos Real.pi_pos hsq
  have hpe : (0 : ℝ) < Real.pi * ε := mul_pos Real.pi_pos hε
  rw [Real.norm_eq_abs, abs_of_nonneg (poissonKernel_nonneg hε p x), poissonKernel_apply hε.le,
    div_le_iff₀ hden, inv_mul_eq_div, le_div_iff₀ hpe]
  nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg (x - p)), Real.pi_pos, hε]

/-! ## The Poisson extension, and the Sokhotski–Plemelj jump -/

/-- The Poisson extension of `μ` to the upper half-plane, `(P_ε * μ)(x)`.  By
`im_cauchyTransform_eq` this is `-(1/π) Im G(x + iε)`, the quantity whose boundary limit
`subsec:riesz-phase` identifies with the Riesz density. -/
noncomputable def poissonExtension (μ : Measure ℝ) (ε x : ℝ) : ℝ :=
  ∫ p, poissonKernel ε p x ∂μ

theorem poissonExtension_apply (μ : Measure ℝ) (ε x : ℝ) :
    poissonExtension μ ε x = ∫ p, poissonKernel ε p x ∂μ := rfl

theorem poissonExtension_nonneg {μ : Measure ℝ} {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 ≤ poissonExtension μ ε x :=
  integral_nonneg fun p => poissonKernel_nonneg hε p x

/-- The Poisson representation of the imaginary part of `eq:Gk`'s left-hand side on a horizontal
line above the axis. -/
theorem im_cauchyTransform_eq {μ : Measure ℝ} [IsFiniteMeasure μ] (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (cauchyTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)).im
      = -Real.pi * poissonExtension μ ε x := by
  have hzim : ((x : ℂ) + (ε : ℂ) * Complex.I).im = ε := by simp
  have hint : Integrable
      (fun p : ℝ => (((x : ℂ) + (ε : ℂ) * Complex.I) - (p : ℂ))⁻¹) μ :=
    integrable_cauchyKernel_of_im_ne_zero (by rw [hzim]; exact hε.ne')
  have hpt : ∀ p : ℝ, ((((x : ℂ) + (ε : ℂ) * Complex.I) - (p : ℂ))⁻¹).im
      = -Real.pi * poissonKernel ε p x := by
    intro p
    have hsq : (0 : ℝ) < (x - p) ^ 2 + ε ^ 2 := by
      have h1 := sq_nonneg (x - p); have h2 := pow_pos hε 2; linarith
    have hre : (((x : ℂ) + (ε : ℂ) * Complex.I) - (p : ℂ)).re = x - p := by simp
    have him : (((x : ℂ) + (ε : ℂ) * Complex.I) - (p : ℂ)).im = ε := by simp
    have hA : ((x - p) ^ 2 + ε ^ 2 : ℝ) ≠ 0 := hsq.ne'
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    rw [Complex.inv_im, Complex.normSq_apply, poissonKernel_apply hε.le, hre, him,
      show (x - p) * (x - p) + ε * ε = (x - p) ^ 2 + ε ^ 2 by ring]
    field_simp
  rw [cauchyTransform, poissonExtension_apply, ← integral_const_mul]
  have hi := integral_im (𝕜 := ℂ) hint
  simp only [RCLike.im_eq_complex_im] at hi
  rw [← hi]
  exact integral_congr_ae (.of_forall hpt)

/-- The Sokhotski–Plemelj jump across the real axis: the difference of the boundary values of
`G` at height `±ε` is `-2πi` times the Poisson extension.  Together with
`tendsto_integral_poissonExtension_mul` this is the jump formula `cor:phase-density` uses, in the
weak form in which it is used. -/
theorem cauchyTransform_conj (μ : Measure ℝ) (x ε : ℝ) :
    cauchyTransform μ ((x : ℂ) - (ε : ℂ) * Complex.I)
      = (starRingEnd ℂ) (cauchyTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)) := by
  rw [cauchyTransform, cauchyTransform, ← integral_conj]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change (((x : ℂ) - (ε : ℂ) * Complex.I) - (p : ℂ))⁻¹
    = (starRingEnd ℂ) (((x : ℂ) + (ε : ℂ) * Complex.I) - (p : ℂ))⁻¹
  rw [map_inv₀]
  congr 1
  simp [Complex.ext_iff]

theorem cauchyTransform_sub_reflect {μ : Measure ℝ} [IsFiniteMeasure μ] (x : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    cauchyTransform μ ((x : ℂ) + (ε : ℂ) * Complex.I)
        - cauchyTransform μ ((x : ℂ) - (ε : ℂ) * Complex.I)
      = -(2 * Real.pi * Complex.I) * (poissonExtension μ ε x : ℂ) := by
  rw [cauchyTransform_conj, Complex.sub_conj, im_cauchyTransform_eq x hε]
  push_cast
  ring

/-! ## The Poisson kernel as an approximate identity -/

/-- Rescaling the kernel onto the unit height.  No integrability hypothesis: both sides are
changes of variables of the same integral, and an undefined Bochner integral is `0` on both. -/
theorem integral_poissonKernel_mul (p : ℝ) {ε : ℝ} (hε : 0 < ε) (φ : ℝ → ℝ) :
    ∫ x, poissonKernel ε p x * φ x = ∫ t, poissonKernel 1 0 t * φ (p + ε * t) := by
  set g : ℝ → ℝ := fun x => poissonKernel ε p x * φ x with hg
  have hshift : ∫ y, g (p + y) = ∫ x, g x := integral_add_left_eq_self g p
  have hscale : ∫ t, g (p + ε * t) = |ε⁻¹| • ∫ y, g (p + y) := by
    have := MeasureTheory.Measure.integral_comp_mul_left (fun y => g (p + y)) ε
    simpa using this
  have hpt : ∀ t : ℝ, poissonKernel 1 0 t * φ (p + ε * t) = ε * g (p + ε * t) := by
    intro t
    rw [hg]
    simp only []
    rw [poissonKernel_apply zero_le_one, poissonKernel_apply hε.le]
    have h1 : p + ε * t - p = ε * t := by ring
    rw [h1]
    have hne1 : Real.pi * ((t - 0) ^ 2 + (1 : ℝ) ^ 2) ≠ 0 := by positivity
    have hne2 : Real.pi * ((ε * t) ^ 2 + ε ^ 2) ≠ 0 := by positivity
    field_simp
    ring
  rw [funext hpt, integral_const_mul, hscale, hshift, smul_eq_mul, abs_of_pos (by positivity)]
  field_simp

/-- The Poisson kernel is an approximate identity: for a bounded continuous `φ`, the smoothed
values converge to `φ p` as the height drops to zero. -/
theorem tendsto_integral_poissonKernel_mul {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ}
    (hC : ∀ x, |φ x| ≤ C) (p : ℝ) :
    Tendsto (fun ε : ℝ => ∫ x, poissonKernel ε p x * φ x) (𝓝[>] (0 : ℝ)) (𝓝 (φ p)) := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x, poissonKernel ε p x * φ x) = ∫ t, poissonKernel 1 0 t * φ (p + ε * t) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_poissonKernel_mul p hε φ
  rw [tendsto_congr' hev]
  have hbound : Integrable fun t : ℝ => C * poissonKernel 1 0 t :=
    (integrable_poissonKernel (ε := (1 : ℝ)) 0).const_mul C
  have hmeas : ∀ ε : ℝ, AEStronglyMeasurable
      (fun t : ℝ => poissonKernel 1 0 t * φ (p + ε * t)) volume := fun ε =>
    ((continuous_poissonKernel one_pos 0).mul
      (hφ.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
  have hdom : ∀ ε : ℝ, ∀ᵐ t : ℝ,
      ‖poissonKernel 1 0 t * φ (p + ε * t)‖ ≤ C * poissonKernel 1 0 t := by
    intro ε
    refine .of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernel_nonneg one_pos 0 t), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (poissonKernel_nonneg one_pos 0 t)
  have hptw : ∀ t : ℝ, Tendsto (fun ε : ℝ => poissonKernel 1 0 t * φ (p + ε * t))
      (𝓝[>] (0 : ℝ)) (𝓝 (poissonKernel 1 0 t * φ p)) := by
    intro t
    refine Tendsto.const_mul _ ?_
    have harg : Tendsto (fun ε : ℝ => p + ε * t) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
      have h0 : Tendsto (fun ε : ℝ => p + ε * t) (𝓝 (0 : ℝ)) (𝓝 (p + 0 * t)) :=
        tendsto_const_nhds.add (tendsto_id.mul_const t)
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact (hφ.tendsto p).comp harg
  have key := tendsto_integral_filter_of_dominated_convergence
    (μ := (volume : Measure ℝ)) (l := 𝓝[>] (0 : ℝ))
    (F := fun (ε : ℝ) (t : ℝ) => poissonKernel 1 0 t * φ (p + ε * t))
    (f := fun t : ℝ => poissonKernel 1 0 t * φ p)
    (bound := fun t : ℝ => C * poissonKernel 1 0 t)
    (.of_forall hmeas) (.of_forall hdom) hbound (.of_forall hptw)
  rwa [integral_mul_const, integral_poissonKernel one_pos, one_mul] at key

/-! ## Stieltjes inversion -/

/-- Fubini for the Poisson extension against a bounded continuous test function. -/
theorem integral_poissonExtension_mul {μ : Measure ℝ} [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε)
    {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    ∫ x, poissonExtension μ ε x * φ x = ∫ p, (∫ x, poissonKernel ε p x * φ x) ∂μ := by
  have hCnn : 0 ≤ C := le_trans (abs_nonneg (φ 0)) (hC 0)
  set F : ℝ × ℝ → ℝ := fun q => poissonKernel ε q.1 q.2 * φ q.2 with hF
  have hFcont : Continuous F :=
    (continuous_poissonKernel_uncurry hε).mul (hφ.comp continuous_snd)
  have hslice : ∀ p : ℝ, Integrable (fun x => F (p, x)) := by
    intro p
    refine Integrable.mono' ((integrable_poissonKernel (ε := ε) p).const_mul C)
      ((continuous_poissonKernel hε p).mul hφ).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [hF, Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernel_nonneg hε p x), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (poissonKernel_nonneg hε p x)
  have hnormbd : ∀ p : ℝ, (∫ x, ‖F (p, x)‖) ≤ C := by
    intro p
    have hmono : ∫ x, ‖F (p, x)‖ ≤ ∫ x, C * poissonKernel ε p x := by
      refine integral_mono ((hslice p).norm)
        ((integrable_poissonKernel (ε := ε) p).const_mul C) fun x => ?_
      rw [hF, Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernel_nonneg hε p x), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC x) (poissonKernel_nonneg hε p x)
    rwa [integral_const_mul, integral_poissonKernel hε, mul_one] at hmono
  have hFint : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff hFcont.aestronglyMeasurable).mpr ⟨.of_forall hslice, ?_⟩
    refine Integrable.mono' (integrable_const C)
      (hFcont.aestronglyMeasurable.norm.integral_prod_right') (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    exact hnormbd p
  have hstep : ∫ x, poissonExtension μ ε x * φ x = ∫ x, (∫ p, F (p, x) ∂μ) := by
    refine integral_congr_ae (.of_forall fun x => ?_)
    change poissonExtension μ ε x * φ x = ∫ p, F (p, x) ∂μ
    rw [poissonExtension_apply, hF]
    exact (integral_mul_const (φ x) fun p => poissonKernel ε p x).symm
  rw [hstep, ← integral_integral_swap (f := fun p x => F (p, x)) hFint]

/-- **Stieltjes inversion**, the weak Sokhotski–Plemelj identity.  The Poisson extensions of a
probability measure converge weakly to the measure as the height drops to zero.  By
`im_cauchyTransform_eq` the left-hand side is `-(1/π) ∫ Im G(x + iε) φ(x) dx`, so this recovers
`μ` from the boundary behavior of its Cauchy–Stieltjes transform. -/
theorem tendsto_integral_poissonExtension_mul {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {φ : ℝ → ℝ} (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C) :
    Tendsto (fun ε : ℝ => ∫ x, poissonExtension μ ε x * φ x) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p, φ p ∂μ)) := by
  have hCnn : 0 ≤ C := le_trans (abs_nonneg (φ 0)) (hC 0)
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      (∫ x, poissonExtension μ ε x * φ x) = ∫ p, (∫ x, poissonKernel ε p x * φ x) ∂μ := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_poissonExtension_mul hε hφ hC
  rw [tendsto_congr' hev]
  have hbd : ∀ ε : ℝ, 0 < ε → ∀ p : ℝ, ‖∫ x, poissonKernel ε p x * φ x‖ ≤ C := by
    intro ε hε p
    rw [integral_poissonKernel_mul p hε φ]
    have hle : ‖∫ t, poissonKernel 1 0 t * φ (p + ε * t)‖
        ≤ ∫ t, C * poissonKernel 1 0 t := by
      refine norm_integral_le_of_norm_le ((integrable_poissonKernel (ε := (1:ℝ)) 0).const_mul C)
        (.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (poissonKernel_nonneg one_pos 0 t), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _) (poissonKernel_nonneg one_pos 0 t)
    rwa [integral_const_mul, integral_poissonKernel one_pos, mul_one] at hle
  have hmeas : ∀ ε : ℝ, 0 < ε →
      AEStronglyMeasurable (fun p : ℝ => ∫ x, poissonKernel ε p x * φ x) μ := by
    intro ε hε
    have hcont : Continuous fun q : ℝ × ℝ => poissonKernel ε q.1 q.2 * φ q.2 :=
      (continuous_poissonKernel_uncurry hε).mul (hφ.comp continuous_snd)
    exact hcont.aestronglyMeasurable.integral_prod_right'
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    ?_ ?_ (integrable_const C) (.of_forall fun p => tendsto_integral_poissonKernel_mul hφ hC p)
  · filter_upwards [self_mem_nhdsWithin] with ε hε using hmeas ε hε
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact .of_forall fun p => hbd ε hε p

/-- A probability measure on `[0,1]` is determined by its Cauchy–Stieltjes transform on the
upper half-plane.  This is the uniqueness step `prop:app-L1` invokes when it concludes that the
whole sequence, not merely a subsequence, converges weakly. -/
theorem eq_of_cauchyTransform_eq {μ ν : ProbabilityMeasure ℝ}
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0) (hν : (ν : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (h : ∀ z : ℂ, 0 < z.im → cauchyTransform (μ : Measure ℝ) z = cauchyTransform ν z) :
    μ = ν := by
  have hext : ∀ ε : ℝ, 0 < ε → ∀ x : ℝ,
      poissonExtension (μ : Measure ℝ) ε x = poissonExtension (ν : Measure ℝ) ε x := by
    intro ε hε x
    have hz : (0 : ℝ) < ((x : ℂ) + (ε : ℂ) * Complex.I).im := by simpa using hε
    have h1 := im_cauchyTransform_eq (μ := (μ : Measure ℝ)) x hε
    have h2 := im_cauchyTransform_eq (μ := (ν : Measure ℝ)) x hε
    rw [h _ hz] at h1
    exact mul_left_cancel₀ (neg_ne_zero.mpr Real.pi_ne_zero) (h1.symm.trans h2)
  have hbdd : ∀ k : ℕ, ∫ x, x ^ k ∂(μ : Measure ℝ) = ∫ x, x ^ k ∂(ν : Measure ℝ) := by
    intro k
    set φ : ℝ → ℝ := fun x => clampIcc 0 1 x ^ k with hφdef
    have hφ : Continuous φ := continuous_clampIcc.pow k
    have hC : ∀ x, |φ x| ≤ 1 := by
      intro x
      obtain ⟨h0, h1⟩ := clampIcc_mem_Icc (a := (0:ℝ)) (b := 1) zero_le_one x
      rw [hφdef, abs_of_nonneg (pow_nonneg h0 k)]
      exact pow_le_one₀ h0 h1
    have key : ∫ p, φ p ∂(μ : Measure ℝ) = ∫ p, φ p ∂(ν : Measure ℝ) := by
      refine tendsto_nhds_unique (tendsto_integral_poissonExtension_mul hφ hC) ?_
      have hcongr : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
          (∫ x, poissonExtension (μ : Measure ℝ) ε x * φ x)
            = ∫ x, poissonExtension (ν : Measure ℝ) ε x * φ x := by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        refine integral_congr_ae (.of_forall fun x => ?_)
        change poissonExtension (μ : Measure ℝ) ε x * φ x
          = poissonExtension (ν : Measure ℝ) ε x * φ x
        rw [hext ε hε x]
      exact (tendsto_congr' hcongr).mpr (tendsto_integral_poissonExtension_mul hφ hC)
    rw [integral_congr_of_eqOn hμ (f := fun x : ℝ => x ^ k) (g := φ)
        (fun x hx => by rw [hφdef]; simp only []; rw [clampIcc_eq_self hx]),
      integral_congr_of_eqOn hν (f := fun x : ℝ => x ^ k) (g := φ)
        (fun x hx => by rw [hφdef]; simp only []; rw [clampIcc_eq_self hx])]
    exact key
  exact eq_of_forall_integral_pow_eq hμ hν hbdd

/-! ## The boundary limit, and the `cor:phase-density` identification -/

/-- The one input `subsec:riesz-phase` needs that is not proved here: the boundary limit of
`-(1/π) Im G(x + iε)` as the height drops to zero.

`eq:Gk` writes `G` as `-d/dz log 𝔛_k(1/z)`, and reading its boundary values off the phase
`θ_k` is the analytic continuation of the selected branch to the band — not potential theory.
Everything downstream of the limit is proved: `integral_eq_phase_density` derives the density
identification from this field alone, through `tendsto_integral_poissonExtension_mul`.

Searching Mathlib by statement shape at revision `8e45b0548034eeda677a64e1e0b07837390835b6` —
a boundary limit of a Cauchy-type integral, a Privalov or Plemelj identity, a nontangential
maximal function — returns nothing, and no open pull request supplies one.  What Mathlib does
carry, and what the rest of this file is built from, is the Poisson kernel
(`ProbabilityTheory.cauchyPDFReal`) and the transform itself
(`MeasureTheory.resolventTransform`). -/
structure PlemeljBoundary (G : ℂ → ℂ) (g : ℝ → ℝ) : Prop where
  /-- `-(1/π) Im G(x + iε) → g x` as `ε ↓ 0`, for every real `x`. -/
  boundary : ∀ x : ℝ, Tendsto
    (fun ε : ℝ => -(Real.pi)⁻¹ * (G ((x : ℂ) + (ε : ℂ) * Complex.I)).im) (𝓝[>] (0 : ℝ))
    (𝓝 (g x))

/-- The `cor:phase-density` identification: if the boundary limit exists under an integrable
bound, the limit is the density of the limiting measure against every bounded continuous test
function.  In the paper `G = G_{f,k}` and `g = -θ_k'/π`, so this is
`μ'_{f,k} = -θ_k'/π`, the statement `Rigidity.phase_density_pos` supplies the sign of. -/
theorem integral_eq_phase_density {μ : Measure ℝ} [IsProbabilityMeasure μ] {G : ℂ → ℂ}
    {g φ b : ℝ → ℝ} (hG : ∀ z : ℂ, z.im ≠ 0 → cauchyTransform μ z = G z)
    (hpl : PlemeljBoundary G g) (hφ : Continuous φ) {C : ℝ} (hC : ∀ x, |φ x| ≤ C)
    (hb : Integrable b)
    (hbd : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      ∀ᵐ x : ℝ, ‖poissonExtension μ ε x * φ x‖ ≤ b x) :
    ∫ p, φ p ∂μ = ∫ x, g x * φ x := by
  have hmeas : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x => poissonExtension μ ε x * φ x) volume := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hcont : Continuous fun q : ℝ × ℝ => poissonKernel ε q.2 q.1 :=
      (continuous_poissonKernel_uncurry hε).comp continuous_swap
    exact (hcont.aestronglyMeasurable.integral_prod_right').mul hφ.aestronglyMeasurable
  have hptw : ∀ x : ℝ, Tendsto (fun ε : ℝ => poissonExtension μ ε x * φ x) (𝓝[>] (0 : ℝ))
      (𝓝 (g x * φ x)) := by
    intro x
    refine Tendsto.mul_const _ ?_
    refine (hpl.boundary x).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← hG _ (by simpa using hε.ne'), im_cauchyTransform_eq x hε]
    field_simp
  refine tendsto_nhds_unique (tendsto_integral_poissonExtension_mul hφ hC) ?_
  exact tendsto_integral_filter_of_dominated_convergence b hmeas hbd hb
    (.of_forall hptw)

/-- `PlemeljBoundary` is satisfiable by a measure that is not a point mass and a density that is
not constant, so it is not a disguised contradiction that would discharge everything downstream.
A measure with a bounded continuous density has that density as its boundary limit, which is the
approximate-identity property proved above; the Cauchy distribution of unit scale is the
smallest such witness. -/
theorem plemeljBoundary_nonvacuous :
    PlemeljBoundary (cauchyTransform (volume.withDensity
        fun p => ENNReal.ofReal (poissonKernel 1 0 p))) (poissonKernel 1 0) := by
  set ν : Measure ℝ := volume.withDensity fun p => ENNReal.ofReal (poissonKernel 1 0 p) with hν
  have hdnn : ∀ p : ℝ, 0 ≤ poissonKernel 1 0 p := fun p => poissonKernel_nonneg one_pos 0 p
  haveI hprob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_poissonKernel (ε := (1 : ℝ)) 0)
        (.of_forall hdnn), integral_poissonKernel one_pos]
    simp
  refine ⟨fun x => ?_⟩
  have hrw : ∀ ε : ℝ, 0 < ε →
      -(Real.pi)⁻¹ * (cauchyTransform ν ((x : ℂ) + (ε : ℂ) * Complex.I)).im
        = ∫ t, poissonKernel ε x t * poissonKernel 1 0 t := by
    intro ε hε
    rw [im_cauchyTransform_eq (μ := ν) x hε]
    have hint : poissonExtension ν ε x = ∫ t, poissonKernel ε x t * poissonKernel 1 0 t := by
      rw [poissonExtension_apply, hν,
        integral_withDensity_eq_integral_toReal_smul
          ((continuous_poissonKernel one_pos 0).measurable.ennreal_ofReal)
          (.of_forall fun t => ENNReal.ofReal_lt_top) _]
      refine integral_congr_ae (.of_forall fun t => ?_)
      change (ENNReal.ofReal (poissonKernel 1 0 t)).toReal • poissonKernel ε t x
        = poissonKernel ε x t * poissonKernel 1 0 t
      rw [ENNReal.toReal_ofReal (hdnn t), smul_eq_mul, mul_comm, poissonKernel_comm]
    rw [hint]
    field_simp
  refine Tendsto.congr' ?_
    (tendsto_integral_poissonKernel_mul (φ := poissonKernel 1 0)
      (continuous_poissonKernel one_pos 0) (C := (Real.pi)⁻¹) (fun t => ?_) x)
  · filter_upwards [self_mem_nhdsWithin] with ε hε using (hrw ε hε).symm
  · rw [abs_of_nonneg (hdnn t), poissonKernel_apply zero_le_one]
    rw [div_le_iff₀ (by positivity)]
    have : (0:ℝ) ≤ (t - 0) ^ 2 := sq_nonneg _
    rw [inv_mul_eq_div, le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_pos]

end Increment

namespace Increment

/-! ## The finite-`n` instance of `eq:Gk`, and its limit -/

/-- Integration of a complex-valued function against an empirical measure, the counterpart of
`EdreiClass.integral_empirical`.  No hypothesis on `f`: every function is integrable against a
Dirac measure on a space whose singletons are measurable. -/
theorem integral_empirical_complex {m : ℕ} (ρ : Fin m → ℝ) (f : ℝ → ℂ) :
    ∫ p, f p ∂(empirical ρ) = (m : ℝ)⁻¹ • ∑ j, f (ρ j) := by
  rw [empirical, integral_smul_measure,
    integral_finsetSum_measure (fun j _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- The finite-`n` instance of `eq:Gk`: the Cauchy–Stieltjes transform of the empirical measure
of a finite real root family is the normalized logarithmic derivative of the monic product.
This is the exact counterpart of `EdreiClass.logPotential_empirical` for the transform, and it is
what `eq:app-stieltjes-limit` takes a limit of. -/
theorem cauchyTransform_empirical {m : ℕ} (ρ : Fin m → ℝ) {z : ℂ} (hz : ∀ j, z ≠ (ρ j : ℂ)) :
    cauchyTransform (empirical ρ) z
      = (m : ℝ)⁻¹ • logDeriv (fun w => ∏ j, (w - (ρ j : ℂ))) z := by
  rw [cauchyTransform, integral_empirical_complex]
  congr 1
  rw [logDeriv_fun_prod (f := fun j => fun w : ℂ => w - (ρ j : ℂ)) (s := Finset.univ) (x := z)
    (fun j _ => sub_ne_zero.mpr (hz j)) (fun j _ => (differentiableAt_id.sub_const _))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]

/-- Convergence in ℂ from convergence of the real and imaginary parts. -/
theorem tendsto_complex_of_re_of_im {ι : Type*} {L : Filter ι} {f : ι → ℂ} {w : ℂ}
    (hre : Tendsto (fun i => (f i).re) L (𝓝 w.re))
    (him : Tendsto (fun i => (f i).im) L (𝓝 w.im)) : Tendsto f L (𝓝 w) := by
  have hlim : Tendsto (fun i => ((f i).re : ℂ) + ((f i).im : ℂ) * Complex.I) L
      (𝓝 ((w.re : ℂ) + (w.im : ℂ) * Complex.I)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hre).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp him).mul
        (tendsto_const_nhds (x := Complex.I)))
  simpa only [Complex.re_add_im] using hlim

/-- Off the real axis the Cauchy kernel is bounded and continuous on the unit interval, so weak
convergence of measures carried by it gives convergence of the transforms.  This is what turns
the finite-`n` identity into `eq:Gk` in the limit. -/
theorem tendsto_cauchyTransform_of_tendsto {ι : Type*} {L : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs : ∀ i, (μs i : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0) (hlim : Tendsto μs L (𝓝 μ))
    {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i => cauchyTransform (μs i : Measure ℝ) z) L
      (𝓝 (cauchyTransform (μ : Measure ℝ) z)) := by
  have hcont : Continuous fun p : ℝ => (z - (p : ℂ))⁻¹ := by
    refine (continuous_const.sub Complex.continuous_ofReal).inv₀ fun p h => ?_
    exact hz (by simpa using congrArg Complex.im (sub_eq_zero.mp h))
  have hre : ∀ ν : Measure ℝ, IsFiniteMeasure ν →
      (cauchyTransform ν z).re = ∫ p, ((z - (p : ℂ))⁻¹).re ∂ν := by
    intro ν _
    have hi : Integrable (fun p : ℝ => (z - (p : ℂ))⁻¹) ν :=
      integrable_cauchyKernel_of_im_ne_zero hz
    have := integral_re (𝕜 := ℂ) hi
    simp only [RCLike.re_eq_complex_re] at this
    exact this.symm
  have him : ∀ ν : Measure ℝ, IsFiniteMeasure ν →
      (cauchyTransform ν z).im = ∫ p, ((z - (p : ℂ))⁻¹).im ∂ν := by
    intro ν _
    have hi : Integrable (fun p : ℝ => (z - (p : ℂ))⁻¹) ν :=
      integrable_cauchyKernel_of_im_ne_zero hz
    have := integral_im (𝕜 := ℂ) hi
    simp only [RCLike.im_eq_complex_im] at this
    exact this.symm
  refine tendsto_complex_of_re_of_im ?_ ?_
  · simp only [fun i => hre (μs i : Measure ℝ) inferInstance, hre (μ : Measure ℝ) inferInstance]
    exact tendsto_integral_of_tendsto zero_le_one hμs hμ hlim (Complex.continuous_re.comp hcont)
  · simp only [fun i => him (μs i : Measure ℝ) inferInstance, him (μ : Measure ℝ) inferInstance]
    exact tendsto_integral_of_tendsto zero_le_one hμs hμ hlim (Complex.continuous_im.comp hcont)

/-- `eq:Gk` off the real axis, from the derivative half of `thm:app-cluster` rather than from a
jump formula.  `eq:app-stieltjes-limit` is exactly the hypothesis `hcluster`: the normalized
logarithmic derivatives of the monic rank-`k` polynomials converge to `-𝔛_k'/𝔛_k`.  Given that
and the weak convergence `eq:weak-exterior`, the limiting measure satisfies `eq:Gk`.

This reduces the field `StieltjesLaw.cauchy_eq` to an analytic estimate on the approximants; no
potential theory and no boundary behavior enters, because `z` is off the real axis, which is
where `prop:app-L1` establishes the identity. -/
theorem cauchy_eq_of_tendsto_logDeriv {m : ℕ → ℕ} {ρ : ∀ n, Fin (m n) → ℝ}
    {μs : ℕ → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ} {G : ℂ → ℂ}
    (hemp : ∀ n, (μs n : Measure ℝ) = empirical (ρ n))
    (hroot : ∀ n j, ρ n j ∈ Icc (0 : ℝ) 1)
    (hμ : (μ : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0)
    (hlim : Tendsto μs atTop (𝓝 μ)) {z : ℂ} (hz : z.im ≠ 0)
    (hroots : ∀ n j, z ≠ (ρ n j : ℂ))
    (hcluster : Tendsto
      (fun n => (m n : ℝ)⁻¹ • logDeriv (fun w => ∏ j, (w - (ρ n j : ℂ))) z) atTop (𝓝 (G z))) :
    cauchyTransform (μ : Measure ℝ) z = G z := by
  have hstep : ∀ n, (m n : ℝ)⁻¹ • logDeriv (fun w => ∏ j, (w - (ρ n j : ℂ))) z
      = cauchyTransform (μs n : Measure ℝ) z := fun n => by
    rw [hemp n, cauchyTransform_empirical (ρ n) (hroots n)]
  rw [funext hstep] at hcluster
  exact tendsto_nhds_unique
    (tendsto_cauchyTransform_of_tendsto
      (fun n => by rw [hemp n]; exact empirical_compl_eq_zero measurableSet_Icc (hroot n))
      hμ hlim hz)
    hcluster

end Increment

/-! ## Axiom-footprint guards

The same regression test the rest of the development carries: a `sorry` anywhere in a dependency
chain would make `#print axioms` report `sorryAx`, `#guard_msgs` would error, and the build would
fail. -/

/-- info: 'EdreiClass.missing_of_tendsto_powerSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms missing_of_tendsto_powerSum

/-- info: 'EdreiClass.missing_logPotential_of_tendsto_powerSum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms missing_logPotential_of_tendsto_powerSum

/-- info: 'EdreiClass.Increment.im_cauchyTransform_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.im_cauchyTransform_eq

/-- info: 'EdreiClass.Increment.cauchyTransform_sub_reflect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.cauchyTransform_sub_reflect

/-- info: 'EdreiClass.Increment.tendsto_integral_poissonKernel_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.tendsto_integral_poissonKernel_mul

/-- info: 'EdreiClass.Increment.tendsto_integral_poissonExtension_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.tendsto_integral_poissonExtension_mul

/-- info: 'EdreiClass.Increment.eq_of_cauchyTransform_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.eq_of_cauchyTransform_eq

/-- info: 'EdreiClass.Increment.integral_eq_phase_density' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.integral_eq_phase_density

/-- info: 'EdreiClass.Increment.plemeljBoundary_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.plemeljBoundary_nonvacuous

/-- info: 'EdreiClass.Increment.analyticOn_cauchyTransform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.analyticOn_cauchyTransform

/-- info: 'EdreiClass.Increment.cauchyTransform_empirical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.cauchyTransform_empirical

/-- info: 'EdreiClass.Increment.cauchy_eq_of_tendsto_logDeriv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Increment.cauchy_eq_of_tendsto_logDeriv

end EdreiClass
