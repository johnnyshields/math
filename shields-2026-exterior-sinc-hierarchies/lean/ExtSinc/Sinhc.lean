/-
# The sinc limit is a `sinh` divided difference

`../shields-2026-exterior-sinc-hierarchies.tex`, §5 `lem:weighted-divdiff`,
`eq:weighted-sinc`.  The microscopic edge law of the paper is often described as
a saddle-point asymptotic.  **It is not one, and neither is the determinant
expansion behind it** (`thm:exterior-cluster` (iii)), whose error term is the
geometric `O(q_K^n)` that a gap between two solution moduli produces; a saddle
contributes algebraic `1 + O(1/n)` corrections instead.  Read off the paper's own
proof, the mechanism here is:

* the symmetrized divided difference of `Φ_n(w) = ψ'(w)ψ(w)^{-N_n}H(ψ(w),p(w))`
  is, to leading order, that of the pure exponential `τ^{-N_n}H(τ,p_c)e^{-N_nw/τ}`;
* for a pure exponential the symmetrized divided difference is `sinh`, so the
  ratio `Q_n(w)/Q_n(0)` is exactly `sinhc(N_nw/τ) = sinh(N_nw/τ)/(N_nw/τ)`;
* on the imaginary axis `sinhc(iy) = Real.sinc(y)`, and the chart `p = p(w)` sends
  `p = p_c − λ/n²` to `N_nw/τ → iπ√(λ/𝒞)`.

All three steps are proved here, so the `eq:weighted-sinc` limit holds outright
for the exact exponential model:

    Q_n(w_n(λ))/Q_n(0) → Real.sinc(π√(λ/𝒞)).

What is *not* proved is the first bullet's "to leading order" — the `O(n^{-1})`
relative error from `ψ` and the weight `H`, which the paper gets from Cauchy's
estimate on a disk of radius `2C/n`.  That is a quantitative perturbation
estimate, not a stationary-phase or Laplace-method argument, and it is recorded
in `MathlibGaps` in those terms.

Sorry-free and axiom-clean.
-/
import ExtSinc.Sinc
import ExtSinc.CriticalConstants

open Filter Topology

namespace ExtSinc

/-! ### The hyperbolic cardinal sine -/

/-- `sinhc z = sinh z / z`, with the removable value `sinhc 0 = 1`.  This is the
shape a symmetrized divided difference of an exponential takes. -/
noncomputable def sinhc (z : ℂ) : ℂ := if z = 0 then 1 else Complex.sinh z / z

@[simp] theorem sinhc_zero : sinhc 0 = 1 := by unfold sinhc; rw [ite_eq_left rfl]

theorem sinhc_of_ne {z : ℂ} (hz : z ≠ 0) : sinhc z = Complex.sinh z / z := by
  unfold sinhc; rw [ite_eq_right hz]

/-- **On the imaginary axis the hyperbolic cardinal sine is the ordinary one.**
`sinhc(xi) = sinc x` for real `x`, from `sinh(xi) = i sin x`.  This is the single
step that turns the exponential divided difference of `lem:weighted-divdiff` into
the paper's `sinc` profile. -/
theorem sinhc_mul_I (x : ℝ) : sinhc ((x : ℂ) * Complex.I) = (Real.sinc x : ℂ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
    have hne : (x : ℂ) * Complex.I ≠ 0 := mul_ne_zero hxC Complex.I_ne_zero
    rw [sinhc_of_ne hne, Complex.sinh_mul_I, Real.sinc_of_ne_zero hx, Complex.ofReal_div,
      Complex.ofReal_sin]
    field_simp [Complex.I_ne_zero]

/-- **`sinhc` is the `dslope` of `sinh` at the origin.**  `dslope` is Mathlib's
removable-singularity filling of a slope: `slope sinh 0 z = sinh z / z`, and at
`0` it takes the value `deriv sinh 0 = cosh 0 = 1`.  Mathlib states the real
analogue as `Real.sinc_eq_dslope`; this is the hyperbolic one, and it is what
gives the continuity results below without a hand-rolled slope argument. -/
theorem sinhc_eq_dslope : sinhc = dslope Complex.sinh 0 := by
  ext z
  simp [dslope, Function.update_apply, sinhc, slope, div_eq_inv_mul]

/-- `sinhc` is continuous away from the origin. -/
theorem continuousAt_sinhc_of_ne {z : ℂ} (hz : z ≠ 0) : ContinuousAt sinhc z := by
  rw [sinhc_eq_dslope, continuousAt_dslope_of_ne hz]
  exact Complex.continuous_sinh.continuousAt

/-- `sinhc` is continuous at the origin: `sinh z / z` is the slope of `sinh` at
`0`, whose limit is the derivative `cosh 0 = 1`, which is the removable value. -/
theorem continuousAt_sinhc_zero : ContinuousAt sinhc 0 := by
  rw [sinhc_eq_dslope, continuousAt_dslope_same]
  exact Complex.differentiable_sinh 0

theorem continuous_sinhc : Continuous sinhc := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · exact continuousAt_sinhc_zero
  · exact continuousAt_sinhc_of_ne hz

/-! ### The symmetrized divided difference of an exponential

Paper §5 `lem:weighted-divdiff`.  With `Φ(w) = A e^{-cw}` the numerator of
`Q_n` is `Φ(w) − Φ(−w) = −2A sinh(cw)`, so dividing by `w` and by the removable
value `2Φ'(0) = −2Ac` at `w = 0` leaves exactly `sinhc(cw)`. -/

/-- **Paper §5 `lem:weighted-divdiff`, exact exponential model.**  The
symmetrized divided difference of `Φ(w) = A e^{-cw}` is `−2Ac · sinhc(cw)`.
Its value at `w = 0` — the critical value `eq:weighted-critical` — is `−2Ac`, so
the ratio of `eq:weighted-sinc` is `sinhc(cw)` with no error term. -/
theorem oddPart_exp (A c : ℂ) {w : ℂ} (hw : w ≠ 0) :
    (A * Complex.exp (-(c * w)) - A * Complex.exp (c * w)) / w
      = -(2 * A * c) * sinhc (c * w) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hcw : c * w ≠ 0 := mul_ne_zero hc hw
    have hs : Complex.sinh (c * w)
        = (Complex.exp (c * w) - Complex.exp (-(c * w))) / 2 := rfl
    rw [sinhc_of_ne hcw, hs]
    field_simp
    ring

/-! ### The weighted divided difference of `lem:weighted-divdiff`

The quotient the paper forms is
`Q(w) = −(Φ(w) − Φ(−w))/(2κ p(w) w)`.  For the exact exponential model it is a
`sinhc` outright, with the whole `w`-dependence in `sinhc(cw)` and the whole
`p`-dependence in the prefactor — so the ratio to the critical value `Q(0)` at
`p = p_c` is `(p_c/p)·sinhc(cw)`, with no error term to estimate. -/

/-- Paper §5 `lem:weighted-divdiff` — the weighted symmetrized divided
difference `Q(w) = −(Φ(w) − Φ(−w))/(2κ p(w) w)` for `Φ(w) = A e^{-cw}`. -/
noncomputable def weightedQuot (kappa : ℝ) (A c p w : ℂ) : ℂ :=
  -(1 / (2 * (kappa : ℂ) * p))
    * ((A * Complex.exp (-(c * w)) - A * Complex.exp (c * w)) / w)

/-- **Paper §5 `lem:weighted-divdiff`, exact exponential model.**  The weighted
divided difference is a `sinhc` times a `w`-free prefactor. -/
theorem weightedQuot_eq (kappa : ℝ) (A c p : ℂ) {w : ℂ} (hw : w ≠ 0) :
    weightedQuot kappa A c p w = A * c / ((kappa : ℂ) * p) * sinhc (c * w) := by
  rw [weightedQuot, oddPart_exp A c hw]
  ring

/-- **Paper §5 `eq:weighted-critical` and `eq:weighted-sinc`, the ratio.**  The
divided difference at height `w` and parameter `p`, over its critical value at
`w = 0` and `p = p_c`, is exactly `(p_c/p)·sinhc(cw)`.  The critical value is
`A c/(κ p_c)`, which is `eq:weighted-critical` for this model. -/
theorem weightedQuot_div_crit (kappa : ℝ) (A c p pc : ℂ) {w : ℂ} (hw : w ≠ 0)
    (hkappa : (kappa : ℂ) ≠ 0) (hp : p ≠ 0) (hA : A ≠ 0) (hc : c ≠ 0) :
    weightedQuot kappa A c p w / (A * c / ((kappa : ℂ) * pc))
      = pc / p * sinhc (c * w) := by
  rw [weightedQuot_eq kappa A c p hw]
  field_simp

/-! ### The parameter chart and the edge scaling

Paper §5 `lem:weighted-divdiff`: `p(w) = 1/(p_c^{-1} − κ w²)`.  Along the
imaginary axis `w = iy` this is real, `p(iy) = 1/(p_c^{-1} + κ y²) < p_c`, which
is the branch the sub-critical parameters `p < p_c` sit on. -/

/-- Paper §5 `lem:weighted-divdiff` — the parameter chart restricted to the
imaginary axis: `p(iy) = 1/(p_c⁻¹ + κy²)`. -/
noncomputable def paramChartIm (pc kappa y : ℝ) : ℝ := 1 / (pc⁻¹ + kappa * y ^ 2)

/-- `λ/n² → 0`. -/
theorem tendsto_lam_div_sq (lam : ℝ) :
    Tendsto (fun n : ℕ => lam / (n : ℝ) ^ 2) atTop (nhds 0) :=
  tendsto_const_div_pow lam 2 two_ne_zero

/-- The height `y` in the chart at which the parameter is `p_c − λ/n²`. -/
noncomputable def edgeHeight (pc kappa lam : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (lam / (kappa * pc * (pc - lam / (n : ℝ) ^ 2))) / n

/-- The chart inversion is exact: at height `edgeHeight` the parameter is
`p_c − λ/n²`, whenever that value is still positive. -/
theorem paramChartIm_edgeHeight {pc kappa lam : ℝ} (hpc : 0 < pc) (hkappa : 0 < kappa)
    (hlam : 0 ≤ lam) {n : ℕ} (hn : 0 < n) (hpos : 0 < pc - lam / (n : ℝ) ^ 2) :
    paramChartIm pc kappa (edgeHeight pc kappa lam n) = pc - lam / (n : ℝ) ^ 2 := by
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < kappa * pc * (pc - lam / (n : ℝ) ^ 2) := by positivity
  have hsq : (edgeHeight pc kappa lam n) ^ 2
      = lam / (kappa * pc * (pc - lam / (n : ℝ) ^ 2)) / (n : ℝ) ^ 2 := by
    rw [edgeHeight, div_pow, Real.sq_sqrt (by positivity)]
  have hnum : pc * (n : ℝ) ^ 2 - lam ≠ 0 := by
    have hmul := mul_pos hpos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2)
    have hexp : (pc - lam / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = pc * (n : ℝ) ^ 2 - lam := by
      field_simp
    rw [hexp] at hmul
    exact hmul.ne'
  rw [paramChartIm, hsq]
  field_simp
  ring

/-! ### The limit

Paper §5 `eq:weighted-sinc`.  With `N_n = n + α` the exponential rate is
`N_n w/τ`, and on the imaginary axis `w = i y_n` its modulus tends to
`π√(λ/𝒞)` for `𝒞 = π²κp_c²τ²` — the edge scale `scaleConst` at `f''(τ) = 2κ`. -/

/-- The edge scale in terms of the curvature `κ = f''(τ)/2`:
`𝒞 = π²κp_c²τ² = scaleConst p_c τ (2κ)`. -/
theorem scaleConst_kappa (pc tau kappa : ℝ) :
    scaleConst pc tau (2 * kappa) = Real.pi ^ 2 * kappa * pc ^ 2 * tau ^ 2 := by
  unfold scaleConst; ring

/-- **Paper §5 `eq:weighted-sinc`, the exponential rate.**  The scaled height
`N_n y_n/τ` of the chart converges to the edge argument `π√(λ/𝒞)`. -/
theorem tendsto_edgeHeight_scaled {pc tau kappa lam : ℝ} (hpc : 0 < pc)
    (htau : 0 < tau) (hkappa : 0 < kappa) (hlam : 0 ≤ lam) (alpha : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau)
      atTop (nhds (edgeArg (scaleConst pc tau (2 * kappa)) lam)) := by
  -- Rewrite the target constant as `√(λ/(κ p_c²))/τ`.
  have hpt : (0 : ℝ) < Real.pi * tau := by positivity
  have hC : edgeArg (scaleConst pc tau (2 * kappa)) lam
      = Real.sqrt (lam / (kappa * pc * pc)) / tau := by
    have hrw : lam / (Real.pi ^ 2 * kappa * pc ^ 2 * tau ^ 2)
        = (lam / (kappa * pc * pc)) / (Real.pi * tau) ^ 2 := by
      field_simp
    rw [edgeArg, scaleConst_kappa, hrw,
      Real.sqrt_div (by positivity : (0 : ℝ) ≤ lam / (kappa * pc * pc)),
      Real.sqrt_sq hpt.le]
    field_simp
  rw [hC]
  -- `(n+α) · (√(…)/n) / τ = ((n+α)/n) · √(…) / τ`, eventually in `n`.
  have hfac : (fun n : ℕ => ((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau)
      =ᶠ[atTop] fun n : ℕ => (((n : ℝ) + alpha) / n)
        * Real.sqrt (lam / (kappa * pc * (pc - lam / (n : ℝ) ^ 2))) / tau := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [edgeHeight]
    field_simp
  refine Tendsto.congr' hfac.symm ?_
  -- `(n+α)/n → 1`.
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + alpha) / n) atTop (nhds 1) := by
    have hEq : (fun n : ℕ => ((n : ℝ) + alpha) / n)
        =ᶠ[atTop] fun n : ℕ => 1 + alpha / n := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hnR : ((n : ℝ)) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp
    refine Tendsto.congr' hEq.symm ?_
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat alpha)
  -- `√(λ/(κ p_c (p_c − λ/n²))) → √(λ/(κ p_c²))`.
  have h2 : Tendsto
      (fun n : ℕ => Real.sqrt (lam / (kappa * pc * (pc - lam / (n : ℝ) ^ 2))))
      atTop (nhds (Real.sqrt (lam / (kappa * pc * pc)))) := by
    have hz := tendsto_lam_div_sq lam
    have hlim : Tendsto (fun n : ℕ => kappa * pc * (pc - lam / (n : ℝ) ^ 2)) atTop
        (nhds (kappa * pc * pc)) := by
      simpa using tendsto_const_nhds.mul (tendsto_const_nhds.sub hz)
    exact (Real.continuous_sqrt.tendsto _).comp
      (tendsto_const_nhds.div hlim (by positivity : (0 : ℝ) < kappa * pc * pc).ne')
  simpa using (h1.mul h2).div_const tau

/-- **Paper §5 `eq:weighted-sinc`, exact exponential model — the sinc factor.**
Along the edge scaling `p = p_c − λ/n²` the `sinhc` of the exponential rate
converges to the paper's profile `Real.sinc(π√(λ/𝒞))`. -/
theorem tendsto_sinhc_edgeHeight {pc tau kappa lam : ℝ} (hpc : 0 < pc)
    (htau : 0 < tau) (hkappa : 0 < kappa) (hlam : 0 ≤ lam) (alpha : ℝ) :
    Tendsto (fun n : ℕ =>
        sinhc ((((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau : ℝ) * Complex.I))
      atTop (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) := by
  have hEq : (fun n : ℕ =>
      sinhc ((((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau : ℝ) * Complex.I))
      = fun n : ℕ =>
        ((Real.sinc (((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau) : ℝ) : ℂ) := by
    funext n; exact sinhc_mul_I _
  rw [hEq]
  exact Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((Real.continuous_sinc.tendsto _).comp
      (tendsto_edgeHeight_scaled hpc htau hkappa hlam alpha))

/-- **Paper §5 `eq:weighted-sinc`, exact exponential model — the full ratio.**
For `Φ_n(w) = A e^{-N_n w/τ}` the divided-difference ratio of
`lem:weighted-divdiff` is `(p_c/p)·sinhc(N_n w/τ)`, and along the edge scaling
`p = p_c − λ/n²` at height `w = i y_n(λ)` it converges to the paper's
microscopic edge profile:

    Q_n(w_n(λ))/Q_n(0) → Real.sinc(π√(λ/𝒞)).

This is `eq:weighted-sinc` with the `O(n^{-1})` term absent, which is exactly
what the exact exponential model delivers.  Restoring that term for the true
`Φ_n` — the Cauchy-estimate perturbation from `ψ` and the weight `H` — is the
one step left, and is recorded in `MathlibGaps`. -/
theorem tendsto_edgeRatio_exact {pc tau kappa lam : ℝ} (hpc : 0 < pc)
    (htau : 0 < tau) (hkappa : 0 < kappa) (hlam : 0 ≤ lam) (alpha : ℝ) :
    Tendsto (fun n : ℕ =>
        ((pc / (pc - lam / (n : ℝ) ^ 2) : ℝ) : ℂ)
          * sinhc ((((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau : ℝ) * Complex.I))
      atTop (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) := by
  have hpref : Tendsto (fun n : ℕ => ((pc / (pc - lam / (n : ℝ) ^ 2) : ℝ) : ℂ)) atTop
      (nhds 1) := by
    have hden : Tendsto (fun n : ℕ => pc - lam / (n : ℝ) ^ 2) atTop (nhds pc) := by
      simpa using tendsto_const_nhds.sub (tendsto_lam_div_sq lam)
    have hconst : Tendsto (fun _ : ℕ => pc) atTop (nhds pc) := tendsto_const_nhds
    have hreal : Tendsto (fun n : ℕ => pc / (pc - lam / (n : ℝ) ^ 2)) atTop (nhds 1) := by
      have h := hconst.div hden hpc.ne'
      rwa [div_self hpc.ne'] at h
    have h2 := (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hreal
    rwa [Complex.ofReal_one] at h2
  simpa using hpref.mul (tendsto_sinhc_edgeHeight hpc htau hkappa hlam alpha)

/-! ### The real edge ratio, for every `λ`

`SincInputs.edgeLimit` asks for the limit at every real `λ`, including the
degenerate branch `λ < 0` to the left of the edge, where both the chart height
and the edge argument vanish because `Real.sqrt` of a negative number is `0`.
Collecting the two branches gives a real-valued edge ratio for the exact
exponential model whose limit is the paper's profile at every `λ` — which is what
makes a `SincInputs` witness with a *proved* `edgeLimit` constructible. -/

/-- To the left of the edge the chart height vanishes. -/
theorem edgeHeight_of_neg {pc kappa lam : ℝ} (hpc : 0 < pc) (hkappa : 0 < kappa)
    (hlam : lam < 0) (n : ℕ) : edgeHeight pc kappa lam n = 0 := by
  have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hnn : lam / (n : ℝ) ^ 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlam.le hsq
  have hpos : 0 < pc - lam / (n : ℝ) ^ 2 := by linarith
  have hden : 0 ≤ kappa * pc * (pc - lam / (n : ℝ) ^ 2) :=
    mul_nonneg (mul_nonneg hkappa.le hpc.le) hpos.le
  rw [edgeHeight, Real.sqrt_eq_zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hlam.le hden), zero_div]

/-- To the left of the edge the edge argument vanishes. -/
theorem edgeArg_of_neg {C lam : ℝ} (hC : 0 < C) (hlam : lam < 0) : edgeArg C lam = 0 := by
  rw [edgeArg, Real.sqrt_eq_zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hlam.le hC.le), mul_zero]

/-- **Paper §5 `eq:weighted-sinc`, the exponential rate, at every `λ`.** -/
theorem tendsto_edgeHeight_scaled_all {pc tau kappa : ℝ} (hpc : 0 < pc)
    (htau : 0 < tau) (hkappa : 0 < kappa) (alpha lam : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau)
      atTop (nhds (edgeArg (scaleConst pc tau (2 * kappa)) lam)) := by
  by_cases hlam : 0 ≤ lam
  · exact tendsto_edgeHeight_scaled hpc htau hkappa hlam alpha
  · replace hlam : lam < 0 := not_le.mp hlam
    have hC : 0 < scaleConst pc tau (2 * kappa) := by
      rw [scaleConst_kappa]; positivity
    rw [edgeArg_of_neg hC hlam]
    refine Tendsto.congr (fun n => ?_) tendsto_const_nhds
    rw [edgeHeight_of_neg hpc hkappa hlam n, mul_zero, zero_div]

/-- **Paper §5 `eq:weighted-sinc`, exact exponential model, real form.**  The
divided-difference ratio `(p_c/p)·sinc(N_n y_n/τ)` of `lem:weighted-divdiff`
along the edge scaling `p = p_c − λ/n²`. -/
noncomputable def edgeRatioExp (pc kappa tau alpha : ℝ) (n : ℕ) (lam : ℝ) : ℝ :=
  pc / (pc - lam / (n : ℝ) ^ 2)
    * Real.sinc (((n : ℝ) + alpha) * edgeHeight pc kappa lam n / tau)

/-- **Paper §5 `eq:weighted-sinc`, exact exponential model — the limit, at every
`λ`.**  This is `tendsto_edgeRatio_exact` in the real form
`SincInputs.edgeLimit` asks for, and with no sign restriction on `λ`. -/
theorem tendsto_edgeRatioExp {pc tau kappa : ℝ} (hpc : 0 < pc) (htau : 0 < tau)
    (hkappa : 0 < kappa) (alpha lam : ℝ) :
    Tendsto (fun n : ℕ => edgeRatioExp pc kappa tau alpha n lam) atTop
      (nhds (Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam))) := by
  have hpref : Tendsto (fun n : ℕ => pc / (pc - lam / (n : ℝ) ^ 2)) atTop (nhds 1) := by
    have hden : Tendsto (fun n : ℕ => pc - lam / (n : ℝ) ^ 2) atTop (nhds pc) := by
      simpa using tendsto_const_nhds.sub (tendsto_lam_div_sq lam)
    have h := (tendsto_const_nhds (x := pc) (f := atTop (α := ℕ))).div hden hpc.ne'
    rwa [div_self hpc.ne'] at h
  have hsinc := (Real.continuous_sinc.tendsto _).comp
    (tendsto_edgeHeight_scaled_all hpc htau hkappa alpha lam)
  simpa [edgeRatioExp, Function.comp_def] using hpref.mul hsinc

end ExtSinc
