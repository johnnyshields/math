/-
# The paper's own profile is an `O(1/n)` perturbation of the exponential model

`../shields-2026-exterior-sinc-hierarchies.tex`, §5 `lem:weighted-divdiff`,
`eq:weighted-sinc`.

`EdgePerturbation.tendsto_perturbedEdgeRatio` proves the microscopic sinc limit
for *any* profile presented as `Φ_n(w) = A_n e^{-c_n w}(1 + ε_n(w))` with `ε_n`
analytic on `|w| ≤ R/n` and `‖ε_n‖ ≤ K/n` there.  This module supplies that
presentation for the paper's actual profile
\[
  \Phi_n(w) = \psi'(w)\,\psi(w)^{-N_n}\,H(\psi(w),p(w)),
  \qquad N_n = n + \alpha,
\]
so the sinc law holds for the real object rather than for a hypothesized one.

The presentation is exact and needs no estimate: `ε_n` is *defined* as
`Φ_n/(A_n e^{-c_n w}) − 1` with `A_n = τ^{-N_n}H(τ,p_c)` and `c_n = N_n/τ`, and
the denominator never vanishes, so `perturbed A_n c_n ε_n = Φ_n` identically
(`perturbed_profileEps`).  The work is the *bound*, and it splits into three
brackets, each `1 + O(1/n)` on `|w| ≤ R/n` for a different reason:

1. `ψ'(w) = 1 + O(w)`, because `ψ'` is analytic with `ψ'(0) = 1`;
2. `H(ψ(w),p(w))/H(τ,p_c) = 1 + O(w)`, because the composite is analytic at `0`
   and takes the value `1` there;
3. `ψ(w)^{-N_n}τ^{N_n}e^{N_nw/τ} = exp(-N_n G(w))` with
   `G(w) = log ψ(w) − log τ − w/τ`, and `G` vanishes to order two at `0`
   *because* `ψ'(0) = 1` pins the linear coefficient of `log ψ` at `1/τ`.
   This is the only bracket carrying `N_n`, and `|N_nG(w)| ≤ (n+|α|)M(R/n)²`
   is where the `1/n` is produced.

The uniformity is bought once: `exists_linearBound` and `exists_quadraticBound`
bound the analytic remainders on a *fixed* disk, by Taylor's theorem with an
analytic remainder plus continuity at the center.  Every shrinking disk
`|w| ≤ R/n` sits inside it, so a single constant serves every `n` and no
`n`-dependent analysis is needed.  `Complex.norm_exp_sub_one_le` then turns
bracket 3 into `1 + O(1/n)`, and `‖abd − 1‖ ≤ ‖a−1‖‖b‖‖d‖ + ‖b−1‖‖d‖ + ‖d−1‖`
turns a product of three such into one.

The same profile gives `eq:weighted-critical` outright, with no estimate:
`oddQuot_trueProfile_zero` differentiates `Φ_n` at `0` and reads off
`Q_n(0) = H(τ,p_c)(n + β_H)/(κp_cτ^{N_n+1})` with `β_H = α − τψ''(0) − τH'(0)/H(0)`,
which is `eq:weighted-beta` in the form it is first stated.  The chart's
`p'(0) = 0` is what makes `H'(0)` the paper's `∂_tH(τ,p_c)`, and `MorseShift`
carries the shift to the other form through `ψ''(0) = −f'''(τ)/(3f''(τ))`.

`tendsto_trueProfileEdgeRatio` is the consequence of the bound: `eq:weighted-sinc`
for the paper's profile.  The bound holds for `n` past a threshold rather than for every
`n`, which is what an estimate on a shrinking disk inside a fixed disk of
analyticity can give; a limit at `atTop` does not see the finitely many small
`n`, so the threshold is absorbed by replacing `ε_n` there and transporting the
limit along `Tendsto.congr'`.

Sorry-free and axiom-clean.
-/
import ExtSinc.EdgePerturbation
import ExtSinc.Morse

open Filter Topology Metric

namespace ExtSinc

/-! ### Taylor bounds on a fixed disk

An analytic function is `f(0) + O(w)` near `0`, and one whose value and
derivative both vanish at `0` is `O(w²)`.  Both come from Taylor's theorem with
an analytic remainder (`AnalyticAt.exists_eventuallyEq_sum_add_pow_mul`) together
with continuity of that remainder at the center — no compactness argument and no
Cauchy estimate.  The disk they produce is fixed, which is what makes one
constant serve every `n` downstream. -/

/-- An analytic function is Lipschitz-comparable to its value at the center on
some fixed disk: `‖F(w) − F(0)‖ ≤ M‖w‖`. -/
theorem exists_linearBound {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ w ∈ closedBall (0 : ℂ) r, ‖F w - F 0‖ ≤ M * ‖w‖ := by
  obtain ⟨G, hG, hGeq⟩ := hF.exists_eventuallyEq_sum_add_pow_mul 1
  have hGb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖G z‖ ≤ ‖G 0‖ + 1 := by
    have h := Metric.tendsto_nhds.mp hG.continuousAt 1 one_pos
    filter_upwards [h] with z hz
    have hlt : ‖G z - G 0‖ < 1 := by rwa [dist_eq_norm] at hz
    have htri : ‖G z‖ ≤ ‖G z - G 0‖ + ‖G 0‖ := by
      simpa using norm_add_le (G z - G 0) (G 0)
    linarith
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.mp (hGeq.and hGb)
  refine ⟨r₀ / 2, by positivity, ‖G 0‖ + 1, by positivity, ?_⟩
  intro w hw
  have hwmem : w ∈ ball (0 : ℂ) r₀ := by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨heq, hb⟩ := hsub hwmem
  simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    iteratedDeriv_zero, pow_one, smul_eq_mul] at heq
  rw [heq, show (1 : ℂ) * F 0 + w * G w - F 0 = w * G w from by ring]
  calc ‖w * G w‖ = ‖w‖ * ‖G w‖ := norm_mul _ _
    _ ≤ ‖w‖ * (‖G 0‖ + 1) := by gcongr
    _ = (‖G 0‖ + 1) * ‖w‖ := by ring

/-- An analytic function vanishing to order two at `0` is `O(w²)` on some fixed
disk. -/
theorem exists_quadraticBound {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (h0 : F 0 = 0) (h1 : deriv F 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ M : ℝ, 0 ≤ M ∧
      ∀ w ∈ closedBall (0 : ℂ) r, ‖F w‖ ≤ M * ‖w‖ ^ 2 := by
  obtain ⟨G, hG, hGeq⟩ := hF.exists_eventuallyEq_sum_add_pow_mul 2
  have hGb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖G z‖ ≤ ‖G 0‖ + 1 := by
    have h := Metric.tendsto_nhds.mp hG.continuousAt 1 one_pos
    filter_upwards [h] with z hz
    have hlt : ‖G z - G 0‖ < 1 := by rwa [dist_eq_norm] at hz
    have htri : ‖G z‖ ≤ ‖G z - G 0‖ + ‖G 0‖ := by
      simpa using norm_add_le (G z - G 0) (G 0)
    linarith
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.mp (hGeq.and hGb)
  refine ⟨r₀ / 2, by positivity, ‖G 0‖ + 1, by positivity, ?_⟩
  intro w hw
  have hwmem : w ∈ ball (0 : ℂ) r₀ := by
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨heq, hb⟩ := hsub hwmem
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, iteratedDeriv_zero,
    pow_one, Nat.factorial_one, iteratedDeriv_one, h0, h1,
    smul_eq_mul] at heq
  rw [heq, show (1 : ℂ) * 0 + w * 0 + w ^ 2 * G w = w ^ 2 * G w from by ring]
  calc ‖w ^ 2 * G w‖ = ‖w‖ ^ 2 * ‖G w‖ := by rw [norm_mul, norm_pow]
    _ ≤ ‖w‖ ^ 2 * (‖G 0‖ + 1) := by gcongr
    _ = (‖G 0‖ + 1) * ‖w‖ ^ 2 := by ring

/-! ### The logarithmic remainder

Bracket 3 of the decomposition.  `G(w) = log ψ(w) − log τ − w/τ` measures how far
`log ψ` is from its own linearization, and the Morse normalization `ψ'(0) = 1`
is exactly what makes the linear coefficient `ψ'(0)/ψ(0) = 1/τ` — so `G` vanishes
to order two and `N_nG(w)` is `O(1/n)` on `|w| ≤ R/n`. -/

/-- `G(w) = log ψ(w) − log τ − w/τ`. -/
noncomputable def logRem (ψ : ℂ → ℂ) (τ : ℝ) (w : ℂ) : ℂ :=
  Complex.log (ψ w) - Complex.log (τ : ℂ) - w / (τ : ℂ)

@[simp] theorem logRem_zero {ψ : ℂ → ℂ} {τ : ℝ} (hψ0 : ψ 0 = (τ : ℂ)) :
    logRem ψ τ 0 = 0 := by
  simp [logRem, hψ0]

theorem analyticAt_logRem {ψ : ℂ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hψ : AnalyticAt ℂ ψ 0)
    (hψ0 : ψ 0 = (τ : ℂ)) : AnalyticAt ℂ (logRem ψ τ) 0 := by
  have hs : ψ 0 ∈ Complex.slitPlane := by
    rw [hψ0]; exact Complex.ofReal_mem_slitPlane.mpr hτ
  change AnalyticAt ℂ (fun w => Complex.log (ψ w) - Complex.log (τ : ℂ) - w / (τ : ℂ)) 0
  exact ((hψ.clog hs).sub analyticAt_const).sub
    (analyticAt_id.div_const : AnalyticAt ℂ (fun w : ℂ => w / (τ : ℂ)) 0)

theorem differentiableAt_logRem {ψ : ℂ → ℂ} {τ : ℝ} {w : ℂ}
    (hψ : DifferentiableAt ℂ ψ w) (hs : ψ w ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (logRem ψ τ) w := by
  change DifferentiableAt ℂ (fun z => Complex.log (ψ z) - Complex.log (τ : ℂ) - z / (τ : ℂ)) w
  exact ((hψ.clog hs).sub_const _).sub
    (differentiableAt_id.div_const _ : DifferentiableAt ℂ (fun z : ℂ => z / (τ : ℂ)) w)

/-- **The Morse normalization is what kills the linear term.**  `ψ'(0) = 1` and
`ψ(0) = τ` give `(log ψ)'(0) = 1/τ`, which is exactly the coefficient subtracted
off, so `G'(0) = 0`. -/
theorem deriv_logRem_zero {ψ : ℂ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hψ : AnalyticAt ℂ ψ 0)
    (hψ0 : ψ 0 = (τ : ℂ)) (hψ1 : deriv ψ 0 = 1) : deriv (logRem ψ τ) 0 = 0 := by
  have hs : ψ 0 ∈ Complex.slitPlane := by
    rw [hψ0]; exact Complex.ofReal_mem_slitPlane.mpr hτ
  have hψ' : HasDerivAt ψ 1 0 := hψ1 ▸ hψ.differentiableAt.hasDerivAt
  have hlog : HasDerivAt (fun w => Complex.log (ψ w)) (1 / ψ 0) 0 := hψ'.clog hs
  have hlin : HasDerivAt (fun w : ℂ => w / (τ : ℂ)) (1 / (τ : ℂ)) 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).div_const (τ : ℂ)
  have hsub := (hlog.sub_const (Complex.log (τ : ℂ))).sub hlin
  rw [hψ0, sub_self] at hsub
  exact hsub.deriv

/-! ### The profile, its amplitude and its rate -/

/-- **Paper §5 `lem:weighted-divdiff`.**  The profile
`Φ_n(w) = ψ'(w)ψ(w)^{-N_n}H(ψ(w),p(w))` with `N_n = n + α`, the weight already
composed with the Morse coordinate and the parameter chart. -/
noncomputable def trueProfile (ψ Hc : ℂ → ℂ) (α : ℤ) (n : ℕ) (w : ℂ) : ℂ :=
  deriv ψ w * ψ w ^ (-((n : ℤ) + α)) * Hc w

/-- The amplitude `A_n = τ^{-N_n}H(τ,p_c)` of the exponential model. -/
noncomputable def profileAmp (Hc : ℂ → ℂ) (τ : ℝ) (α : ℤ) (n : ℕ) : ℂ :=
  (τ : ℂ) ^ (-((n : ℤ) + α)) * Hc 0

/-- The rate `c_n = N_n/τ` of the exponential model. -/
noncomputable def profileRate (τ : ℝ) (α : ℤ) (n : ℕ) : ℝ := ((n : ℝ) + (α : ℝ)) / τ

/-- The relative correction `ε_n(w) = Φ_n(w)/(A_ne^{-c_nw}) − 1`. -/
noncomputable def profileEps (ψ Hc : ℂ → ℂ) (τ : ℝ) (α : ℤ) (n : ℕ) (w : ℂ) : ℂ :=
  trueProfile ψ Hc α n w
      / (profileAmp Hc τ α n * Complex.exp (-(((profileRate τ α n : ℝ) : ℂ) * w))) - 1

theorem profileAmp_ne_zero {Hc : ℂ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hH0 : Hc 0 ≠ 0)
    (α : ℤ) (n : ℕ) : profileAmp Hc τ α n ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ (Complex.ofReal_ne_zero.mpr hτ.ne')) hH0

/-- **The presentation is exact.**  `ε_n` is defined by dividing, and the divisor
never vanishes, so the perturbed exponential model *is* the paper's profile — no
estimate enters here. -/
theorem perturbed_profileEps {ψ Hc : ℂ → ℂ} {τ : ℝ} (hτ : 0 < τ) (hH0 : Hc 0 ≠ 0)
    (α : ℤ) (n : ℕ) :
    perturbed (profileAmp Hc τ α n) ((profileRate τ α n : ℝ) : ℂ)
        (profileEps ψ Hc τ α n) = trueProfile ψ Hc α n := by
  funext w
  have hD : profileAmp Hc τ α n * Complex.exp (-(((profileRate τ α n : ℝ) : ℂ) * w)) ≠ 0 :=
    mul_ne_zero (profileAmp_ne_zero hτ hH0 α n) (Complex.exp_ne_zero _)
  rw [perturbed_apply, profileEps,
    show (1 : ℂ) + (trueProfile ψ Hc α n w
        / (profileAmp Hc τ α n * Complex.exp (-(((profileRate τ α n : ℝ) : ℂ) * w))) - 1)
      = trueProfile ψ Hc α n w
        / (profileAmp Hc τ α n * Complex.exp (-(((profileRate τ α n : ℝ) : ℂ) * w))) from by
      ring]
  field_simp
  exact mul_div_cancel_left₀ _ (profileAmp_ne_zero hτ hH0 α n)

/-- The exponential form of the middle bracket: `\exp(-N G(w))` is exactly
`ψ(w)^{-N}τ^{N}e^{Nw/τ}`. -/
theorem exp_logRem {ψ : ℂ → ℂ} {τ : ℝ} (hτ : 0 < τ) {w : ℂ} (hw : ψ w ≠ 0) (N : ℤ) :
    Complex.exp (-((N : ℂ) * logRem ψ τ w))
      = ψ w ^ (-N) * (τ : ℂ) ^ N * Complex.exp ((N : ℂ) * w / (τ : ℂ)) := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have h1 : Complex.exp (((-N : ℤ) : ℂ) * Complex.log (ψ w)) = ψ w ^ (-N) := by
    rw [Complex.exp_int_mul, Complex.exp_log hw]
  have h2 : Complex.exp (((N : ℤ) : ℂ) * Complex.log (τ : ℂ)) = (τ : ℂ) ^ N := by
    rw [Complex.exp_int_mul, Complex.exp_log hτC]
  rw [logRem, show -((N : ℂ) * (Complex.log (ψ w) - Complex.log (τ : ℂ) - w / (τ : ℂ)))
      = ((-N : ℤ) : ℂ) * Complex.log (ψ w)
        + (((N : ℤ) : ℂ) * Complex.log (τ : ℂ) + (N : ℂ) * w / (τ : ℂ)) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, h1, h2]
  ring

/-- **The three brackets.**  Wherever `ψ(w) ≠ 0`,
`1 + ε_n(w) = ψ'(w)·exp(-N_nG(w))·H(ψ(w),p(w))/H(τ,p_c)`.  This is the
decomposition the bound is read off. -/
theorem profileEps_eq {ψ Hc : ℂ → ℂ} {τ : ℝ} (hτ : 0 < τ) (α : ℤ) (n : ℕ)
    (hH0 : Hc 0 ≠ 0) {w : ℂ} (hw : ψ w ≠ 0) :
    profileEps ψ Hc τ α n w
      = deriv ψ w * Complex.exp (-((((n : ℤ) + α : ℤ) : ℂ) * logRem ψ τ w))
          * (Hc w / Hc 0) - 1 := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hD : profileAmp Hc τ α n * Complex.exp (-(((profileRate τ α n : ℝ) : ℂ) * w)) ≠ 0 :=
    mul_ne_zero (profileAmp_ne_zero hτ hH0 α n) (Complex.exp_ne_zero _)
  have hrate : ((profileRate τ α n : ℝ) : ℂ) = (((n : ℤ) + α : ℤ) : ℂ) / (τ : ℂ) := by
    rw [profileRate]; push_cast; ring
  have hkey : trueProfile ψ Hc α n w
      = (profileAmp Hc τ α n * Complex.exp (-(((profileRate τ α n : ℝ) : ℂ) * w)))
        * (deriv ψ w * Complex.exp (-((((n : ℤ) + α : ℤ) : ℂ) * logRem ψ τ w))
            * (Hc w / Hc 0)) := by
    rw [trueProfile, profileAmp, hrate, exp_logRem hτ hw ((n : ℤ) + α)]
    have he : Complex.exp (-((((n : ℤ) + α : ℤ) : ℂ) / (τ : ℂ) * w))
        = (Complex.exp ((((n : ℤ) + α : ℤ) : ℂ) * w / (τ : ℂ)))⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have h1 : ψ w ^ ((n : ℤ) + α) ≠ 0 := zpow_ne_zero _ hw
    have h2 : (τ : ℂ) ^ ((n : ℤ) + α) ≠ 0 := zpow_ne_zero _ hτC
    have h3 : Complex.exp ((((n : ℤ) + α : ℤ) : ℂ) * w / (τ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    rw [he]
    simp only [zpow_neg]
    field_simp
  rw [profileEps, hkey, mul_div_cancel_left₀ _ hD]

/-! ### The bound

The three brackets, each `1 + O(1/n)` on `|w| ≤ R/n`, and their product.  The
constants come off a fixed disk, so the only `n` in the estimate is the one the
shrinking disk supplies: `|N_n| ≤ 2n` against `|w|² ≤ (R/n)²` leaves
`2MR²/n` in the exponent, and `‖e^z − 1‖ ≤ 2‖z‖` carries it to the bracket. -/

/-- **Paper §5 `lem:weighted-divdiff`, the perturbation estimate for the paper's
own profile.**  For every `R` there are a constant `K` and a threshold past which
the relative correction `ε_n` of `Φ_n(w) = ψ'(w)ψ(w)^{-N_n}H(ψ(w),p(w))` is
analytic on `|w| ≤ R/n` and bounded by `K/n` there.  These are exactly the two
inputs `EdgePerturbation.tendsto_perturbedEdgeRatio` names. -/
theorem exists_profileEps_bound {ψ Hc : ℂ → ℂ} {τ : ℝ} (hτ : 0 < τ) (α : ℤ)
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = (τ : ℂ)) (hψ1 : deriv ψ 0 = 1)
    (hH : AnalyticAt ℂ Hc 0) (hH0 : Hc 0 ≠ 0) {R : ℝ} (hR : 0 < R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      DifferentiableOn ℂ (profileEps ψ Hc τ α n) (closedBall 0 (R / (n : ℝ))) ∧
      ∀ w ∈ closedBall (0 : ℂ) (R / (n : ℝ)),
        ‖profileEps ψ Hc τ α n w‖ ≤ K / (n : ℝ) := by
  have hτs : (τ : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr hτ
  have hψs0 : ψ 0 ∈ Complex.slitPlane := by rw [hψ0]; exact hτs
  have hH0n : (0 : ℝ) < ‖Hc 0‖ := norm_pos_iff.mpr hH0
  obtain ⟨r₁, hr₁, M₁, hM₁, hb₁⟩ := exists_linearBound hψ.deriv
  obtain ⟨r₂, hr₂, M₂, hM₂, hb₂⟩ := exists_linearBound hH
  obtain ⟨r₃, hr₃, M₃, hM₃, hb₃⟩ := exists_quadraticBound
    (analyticAt_logRem hτ hψ hψ0) (logRem_zero hψ0) (deriv_logRem_zero hτ hψ hψ0 hψ1)
  -- a fixed disk on which `ψ`, `ψ'` and `H` are analytic and `ψ` stays off the slit
  have hgood : ∀ᶠ z in 𝓝 (0 : ℂ),
      AnalyticAt ℂ ψ z ∧ AnalyticAt ℂ (deriv ψ) z ∧ AnalyticAt ℂ Hc z ∧
        ψ z ∈ Complex.slitPlane := by
    have hs : ∀ᶠ z in 𝓝 (0 : ℂ), ψ z ∈ Complex.slitPlane :=
      hψ.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hψs0)
    filter_upwards [hψ.eventually_analyticAt, hψ.deriv.eventually_analyticAt,
      hH.eventually_analyticAt, hs] with z h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r₄', hr₄', hsub₄⟩ := Metric.mem_nhds_iff.mp hgood
  obtain ⟨r₄, hr₄, hball₄⟩ : ∃ r : ℝ, 0 < r ∧ ∀ w ∈ closedBall (0 : ℂ) r,
      AnalyticAt ℂ ψ w ∧ AnalyticAt ℂ (deriv ψ) w ∧ AnalyticAt ℂ Hc w ∧
        ψ w ∈ Complex.slitPlane := by
    refine ⟨r₄' / 2, by positivity, fun w hw => hsub₄ ?_⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [mem_ball_zero_iff]
    linarith
  obtain ⟨r₀, hr₀, hr₀₁, hr₀₂, hr₀₃, hr₀₄⟩ :
      ∃ r : ℝ, 0 < r ∧ r ≤ r₁ ∧ r ≤ r₂ ∧ r ≤ r₃ ∧ r ≤ r₄ :=
    ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨C, hC, hC₁, hC₂, hC₃⟩ :
      ∃ C : ℝ, 0 ≤ C ∧ M₁ * R ≤ C ∧ M₂ / ‖Hc 0‖ * R ≤ C ∧ 4 * M₃ * R ^ 2 ≤ C :=
    ⟨max (max (M₁ * R) (M₂ / ‖Hc 0‖ * R)) (4 * M₃ * R ^ 2),
      (mul_nonneg hM₁ hR.le).trans ((le_max_left _ _).trans (le_max_left _ _)),
      (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  refine ⟨7 * C, by linarith, ?_⟩
  have hnat : ∀ X : ℝ, ∀ᶠ n : ℕ in atTop, X ≤ (n : ℝ) := fun X =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop X
  filter_upwards [eventually_gt_atTop 0, hnat (R / r₀), hnat |(α : ℝ)|,
    hnat (2 * M₃ * R ^ 2), hnat C] with n hn hnr hnα hnM hnC
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : ∀ x y : ℝ, x ≤ y → x / (n : ℝ) ≤ y / (n : ℝ) := fun x y h => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hnR.le)
  have hRn : R / (n : ℝ) ≤ r₀ := by
    rw [div_le_iff₀ hnR]
    rw [div_le_iff₀ hr₀] at hnr
    linarith
  have hmem : ∀ (s : ℝ), r₀ ≤ s → ∀ w ∈ closedBall (0 : ℂ) (R / (n : ℝ)),
      w ∈ closedBall (0 : ℂ) s := fun s hs w hw =>
    mem_closedBall_zero_iff.mpr
      (((mem_closedBall_zero_iff.mp hw).trans hRn).trans hs)
  -- the three-bracket form, valid on the whole shrinking disk
  have hform : ∀ w ∈ closedBall (0 : ℂ) (R / (n : ℝ)),
      profileEps ψ Hc τ α n w
        = deriv ψ w * Complex.exp (-((((n : ℤ) + α : ℤ) : ℂ) * logRem ψ τ w))
            * (Hc w / Hc 0) - 1 := fun w hw =>
    profileEps_eq hτ α n hH0
      (Complex.slitPlane_ne_zero (hball₄ w (hmem r₄ hr₀₄ w hw)).2.2.2)
  constructor
  · -- differentiability on the shrinking disk
    have hd : DifferentiableOn ℂ
        (fun w => deriv ψ w * Complex.exp (-((((n : ℤ) + α : ℤ) : ℂ) * logRem ψ τ w))
            * (Hc w / Hc 0) - 1) (closedBall 0 (R / (n : ℝ))) := by
      intro w hw
      obtain ⟨hg1, hg2, hg3, hg4⟩ := hball₄ w (hmem r₄ hr₀₄ w hw)
      refine DifferentiableAt.differentiableWithinAt ?_
      refine ((hg2.differentiableAt.mul ?_).mul ?_).sub_const 1
      · exact (((differentiableAt_logRem hg1.differentiableAt hg4).const_mul _).neg).cexp
      · exact hg3.differentiableAt.div_const _
    exact hd.congr hform
  · -- the `O(1/n)` bound
    intro w hw
    have hwn : ‖w‖ ≤ R / (n : ℝ) := mem_closedBall_zero_iff.mp hw
    rw [hform w hw]
    set a := deriv ψ w with hadef
    set b := Complex.exp (-((((n : ℤ) + α : ℤ) : ℂ) * logRem ψ τ w)) with hbdef
    set d := Hc w / Hc 0 with hddef
    have hCn : C / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr hnC
    -- bracket 1: `ψ'(w) = 1 + O(w)`
    have ha : ‖a - 1‖ ≤ C / (n : ℝ) := by
      have h := hb₁ w (hmem r₁ hr₀₁ w hw)
      rw [hψ1] at h
      calc ‖a - 1‖ ≤ M₁ * ‖w‖ := h
        _ ≤ M₁ * (R / (n : ℝ)) := mul_le_mul_of_nonneg_left hwn hM₁
        _ = M₁ * R / (n : ℝ) := by ring
        _ ≤ C / (n : ℝ) := hdiv _ _ hC₁
    -- bracket 2: `H(ψ(w),p(w))/H(τ,p_c) = 1 + O(w)`
    have hdb : ‖d - 1‖ ≤ C / (n : ℝ) := by
      have h := hb₂ w (hmem r₂ hr₀₂ w hw)
      have hrw : d - 1 = (Hc w - Hc 0) / Hc 0 := by rw [hddef]; field_simp
      rw [hrw, norm_div]
      calc ‖Hc w - Hc 0‖ / ‖Hc 0‖ ≤ M₂ * ‖w‖ / ‖Hc 0‖ := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hH0n.le)
        _ = M₂ / ‖Hc 0‖ * ‖w‖ := by ring
        _ ≤ M₂ / ‖Hc 0‖ * (R / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hwn (by positivity)
        _ = M₂ / ‖Hc 0‖ * R / (n : ℝ) := by ring
        _ ≤ C / (n : ℝ) := hdiv _ _ hC₂
    -- bracket 3: the only one carrying `N_n`
    have hNn : ‖((((n : ℤ) + α : ℤ)) : ℂ)‖ ≤ 2 * (n : ℝ) := by
      have hcast : ((((n : ℤ) + α : ℤ)) : ℂ) = (((n : ℝ) + (α : ℝ) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs]
      have habs : |(n : ℝ) + (α : ℝ)| ≤ (n : ℝ) + |(α : ℝ)| := by
        calc |(n : ℝ) + (α : ℝ)| ≤ |(n : ℝ)| + |(α : ℝ)| := abs_add_le _ _
          _ = (n : ℝ) + |(α : ℝ)| := by rw [abs_of_nonneg (Nat.cast_nonneg n)]
      linarith
    have hzn : ‖-((((n : ℤ) + α : ℤ) : ℂ) * logRem ψ τ w)‖ ≤ 2 * M₃ * R ^ 2 / (n : ℝ) := by
      rw [norm_neg, norm_mul]
      have hin : ‖logRem ψ τ w‖ ≤ M₃ * (R / (n : ℝ)) ^ 2 := by
        calc ‖logRem ψ τ w‖ ≤ M₃ * ‖w‖ ^ 2 := hb₃ w (hmem r₃ hr₀₃ w hw)
          _ ≤ M₃ * (R / (n : ℝ)) ^ 2 := by
              refine mul_le_mul_of_nonneg_left ?_ hM₃
              gcongr
      calc ‖((((n : ℤ) + α : ℤ)) : ℂ)‖ * ‖logRem ψ τ w‖
          ≤ 2 * (n : ℝ) * (M₃ * (R / (n : ℝ)) ^ 2) :=
            mul_le_mul hNn hin (norm_nonneg _) (by positivity)
        _ = 2 * M₃ * R ^ 2 / (n : ℝ) := by field_simp
    have hz1 : ‖-((((n : ℤ) + α : ℤ) : ℂ) * logRem ψ τ w)‖ ≤ 1 :=
      hzn.trans ((div_le_one hnR).mpr hnM)
    have hbb : ‖b - 1‖ ≤ C / (n : ℝ) := by
      calc ‖b - 1‖ ≤ 2 * ‖-((((n : ℤ) + α : ℤ) : ℂ) * logRem ψ τ w)‖ :=
            Complex.norm_exp_sub_one_le hz1
        _ ≤ 2 * (2 * M₃ * R ^ 2 / (n : ℝ)) := by linarith
        _ = 4 * M₃ * R ^ 2 / (n : ℝ) := by ring
        _ ≤ C / (n : ℝ) := hdiv _ _ hC₃
    -- the product of three `1 + O(1/n)` factors
    have hbn : ‖b‖ ≤ 2 := by
      have h1 : ‖b‖ ≤ ‖b - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (b - 1) (1 : ℂ)
      rw [norm_one] at h1
      linarith
    have hdn : ‖d‖ ≤ 2 := by
      have h1 : ‖d‖ ≤ ‖d - 1‖ + ‖(1 : ℂ)‖ := by simpa using norm_add_le (d - 1) (1 : ℂ)
      rw [norm_one] at h1
      linarith
    have hCnn : (0 : ℝ) ≤ C / (n : ℝ) := div_nonneg hC hnR.le
    have hsplit : a * b * d - 1 = (a - 1) * (b * d) + (b - 1) * d + (d - 1) := by ring
    rw [hsplit]
    have e1 : ‖(a - 1) * (b * d)‖ ≤ C / (n : ℝ) * (2 * 2) := by
      rw [norm_mul, norm_mul]
      exact mul_le_mul ha (mul_le_mul hbn hdn (norm_nonneg _) (by norm_num))
        (by positivity) hCnn
    have e2 : ‖(b - 1) * d‖ ≤ C / (n : ℝ) * 2 := by
      rw [norm_mul]
      exact mul_le_mul hbb hdn (norm_nonneg _) hCnn
    calc ‖(a - 1) * (b * d) + (b - 1) * d + (d - 1)‖
        ≤ ‖(a - 1) * (b * d)‖ + ‖(b - 1) * d‖ + ‖d - 1‖ := norm_add₃_le
      _ ≤ C / (n : ℝ) * (2 * 2) + C / (n : ℝ) * 2 + C / (n : ℝ) := by
          linarith
      _ = 7 * C / (n : ℝ) := by ring

/-! ### The sinc law for the paper's profile

`tendsto_perturbedEdgeRatio` is stated for a presentation valid at *every* `n`,
while `exists_profileEps_bound` supplies one past a threshold — an estimate on a
disk of radius `R/n` inside a fixed disk of analyticity cannot do better.  A limit
at `atTop` does not see the finitely many small `n`, so `ε_n` is replaced there by
the identity (which satisfies the same two hypotheses with `K = R`) and the limit
is transported back along `Tendsto.congr'`. -/

/-- **Paper §5 `eq:weighted-sinc`, for the paper's own profile.**  With `ψ` the
Morse inverse (`ψ(0) = τ`, `ψ'(0) = 1`) and `H(ψ(·),p(·))` the weight composed
with the chart, the symmetrized divided difference of
`Φ_n(w) = ψ'(w)ψ(w)^{-N_n}H(ψ(w),p(w))` at the edge height `w_n(λ)`, over its
critical value, converges to `sinc(π√(λ/𝒞))`.

This is the microscopic sinc law for the actual profile of
`lem:weighted-divdiff`, not for a hypothesized presentation of one. -/
theorem tendsto_trueProfileEdgeRatio {ψ Hc : ℂ → ℂ} {pc tau kappa : ℝ}
    (hpc : 0 < pc) (htau : 0 < tau) (hkappa : 0 < kappa) (α : ℤ) {lam : ℝ} (hlam : 0 < lam)
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = (tau : ℂ)) (hψ1 : deriv ψ 0 = 1)
    (hH : AnalyticAt ℂ Hc 0) (hH0 : Hc 0 ≠ 0) :
    Tendsto (fun n : ℕ =>
        oddQuot kappa ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ) (trueProfile ψ Hc α n)
            (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
          / oddQuot kappa ((pc : ℝ) : ℂ) (trueProfile ψ Hc α n) 0)
      atTop (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) := by
  have hsq : (0 : ℝ) ≤ Real.sqrt (lam / (kappa * pc * pc)) := Real.sqrt_nonneg _
  have hR : 0 < Real.sqrt (lam / (kappa * pc * pc)) + 1 := by linarith
  have hRlam : Real.sqrt (lam / (kappa * pc * pc))
      < Real.sqrt (lam / (kappa * pc * pc)) + 1 := by linarith
  obtain ⟨K, hK, hev⟩ := exists_profileEps_bound htau α hψ hψ0 hψ1 hH hH0 hR
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp hev
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℂ → ℂ,
      ∀ n, ε n = if n₀ ≤ n then profileEps ψ Hc tau α n else id := ⟨_, fun _ => rfl⟩
  have hdivn : ∀ n : ℕ, 0 < n → ∀ x y : ℝ, x ≤ y → x / (n : ℝ) ≤ y / (n : ℝ) := by
    intro n hn x y h
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right h (inv_nonneg.mpr hnR.le)
  have hA : ∀ n, profileAmp Hc tau α n ≠ 0 := fun n => profileAmp_ne_zero htau hH0 α n
  have hdiff : ∀ n : ℕ, 0 < n →
      DifferentiableOn ℂ (ε n) (closedBall 0 ((Real.sqrt (lam / (kappa * pc * pc)) + 1)
        / (n : ℝ))) := by
    intro n hn
    rw [hε n]
    by_cases h : n₀ ≤ n
    · rw [ite_eq_left h]; exact (hn₀ n h).1
    · rw [ite_eq_right h]; exact differentiable_id.differentiableOn
  have hbnd : ∀ n : ℕ, 0 < n → ∀ z ∈ closedBall (0 : ℂ)
      ((Real.sqrt (lam / (kappa * pc * pc)) + 1) / (n : ℝ)),
      ‖ε n z‖ ≤ max K (Real.sqrt (lam / (kappa * pc * pc)) + 1) / (n : ℝ) := by
    intro n hn z hz
    rw [hε n]
    by_cases h : n₀ ≤ n
    · rw [ite_eq_left h]
      exact ((hn₀ n h).2 z hz).trans (hdivn n hn _ _ (le_max_left _ _))
    · rw [ite_eq_right h]
      exact (mem_closedBall_zero_iff.mp hz).trans (hdivn n hn _ _ (le_max_right _ _))
  have hmain := tendsto_perturbedEdgeRatio (pc := pc) (tau := tau) (kappa := kappa)
    (ε := ε) (K := max K (Real.sqrt (lam / (kappa * pc * pc)) + 1))
    hpc htau hkappa (α : ℝ) hlam hA hR hRlam hdiff hbnd
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hfun : perturbed (profileAmp Hc tau α n)
      ((((n : ℝ) + (α : ℝ)) / tau : ℝ) : ℂ) (ε n) = trueProfile ψ Hc α n := by
    rw [hε n, ite_eq_left hn]
    exact perturbed_profileEps htau hH0 α n
  rw [hfun]

/-! ### The weight, composed from a genuine two-variable `H`

`lem:weighted-divdiff` hypothesises `H(t,p)` holomorphic near `(τ,p_c)` with
`H(τ,p_c) ≠ 0`, evaluated along `t = ψ(w)`, `p = p(w) = 1/(p_c^{-1} − κw²)`.  The
analysis above sees only the composite, so this section produces it: the chart is
analytic at `0` with `p(0) = p_c`, and composing a two-variable analytic `H` with
`(ψ,p)` gives an analytic function of `w` whose value at `0` is `H(τ,p_c)`. -/

/-- **Paper §5 `lem:weighted-divdiff`.**  The parameter chart
`p(w) = 1/(p_c^{-1} − κw²)`. -/
noncomputable def paramChart (pc kappa : ℝ) (w : ℂ) : ℂ :=
  1 / ((pc : ℂ)⁻¹ - (kappa : ℂ) * w ^ 2)

@[simp] theorem paramChart_zero {pc kappa : ℝ} (hpc : pc ≠ 0) :
    paramChart pc kappa 0 = (pc : ℂ) := by
  have : (pc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpc
  simp [paramChart]

theorem analyticAt_paramChart {pc kappa : ℝ} (hpc : pc ≠ 0) :
    AnalyticAt ℂ (paramChart pc kappa) 0 := by
  have hpcC : (pc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpc
  change AnalyticAt ℂ (fun w => 1 / ((pc : ℂ)⁻¹ - (kappa : ℂ) * w ^ 2)) 0
  refine analyticAt_const.div (analyticAt_const.sub (analyticAt_const.mul ?_)) ?_
  · exact analyticAt_id.pow 2
  · simpa using inv_ne_zero hpcC

/-- **Paper §5 `lem:weighted-divdiff`, the weight along the chart.**  If `H` is
analytic at `(τ,p_c)` then `w ↦ H(ψ(w),p(w))` is analytic at `0` and takes the
value `H(τ,p_c)` there — so it is an admissible `Hc` for `trueProfile`, and it is
nonzero at `0` exactly when the paper's `H(τ,p_c) ≠ 0` holds. -/
theorem analyticAt_weightComp {H : ℂ × ℂ → ℂ} {ψ : ℂ → ℂ} {tau pc kappa : ℝ}
    (hpc : pc ≠ 0) (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = (tau : ℂ))
    (hH : AnalyticAt ℂ H ((tau : ℂ), (pc : ℂ))) :
    AnalyticAt ℂ (fun w => H (ψ w, paramChart pc kappa w)) 0 ∧
      (fun w => H (ψ w, paramChart pc kappa w)) 0 = H ((tau : ℂ), (pc : ℂ)) := by
  have hp0 : paramChart pc kappa 0 = (pc : ℂ) := paramChart_zero hpc
  refine ⟨?_, by simp [hψ0, hp0]⟩
  have hH' : AnalyticAt ℂ H (ψ 0, paramChart pc kappa 0) := by
    rw [hψ0, hp0]; exact hH
  exact hH'.comp₂ hψ (analyticAt_paramChart hpc)

/-! ### The chain, end to end

`Morse.exists_morse_inverse` produces `ψ` from `f''(τ) ≠ 0` alone, with exactly
the two normalizations this module consumes (`ψ(0) = τ`, `ψ'(0) = 1`).  Feeding it
in closes the route from a quadratic critical point of `f` at a positive real `τ`
to the microscopic sinc law of `eq:weighted-sinc`, with no hypothesis on the
profile left standing. -/

/-- **Paper §5 `thm:double-pole` and `lem:weighted-divdiff`, joined.**  At a
quadratic critical point of `f` sitting at a positive real `τ`, with real
curvature `f''(τ) = 2κ > 0`, the Morse coordinate `ψ` exists with the paper's
normalizations, and the divided-difference ratio of the profile built from it
converges to `sinc(π√(λ/𝒞))`. -/
theorem tendsto_morseProfileEdgeRatio {f Hc : ℂ → ℂ} {m : ℂ} {pc tau kappa : ℝ}
    (hpc : 0 < pc) (htau : 0 < tau) (hkappa : 0 < kappa) (α : ℤ) {lam : ℝ} (hlam : 0 < lam)
    (hf : AnalyticAt ℂ f (tau : ℂ)) (hm : f (tau : ℂ) = m) (h1 : deriv f (tau : ℂ) = 0)
    (h2 : iteratedDeriv 2 f (tau : ℂ) = ((2 * kappa : ℝ) : ℂ))
    (hH : AnalyticAt ℂ Hc 0) (hH0 : Hc 0 ≠ 0) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ 0 ∧ ψ 0 = (tau : ℂ) ∧ deriv ψ 0 = 1 ∧
      (∀ᶠ w in 𝓝 (0 : ℂ), f (ψ w) = m + (kappa : ℂ) * w ^ 2) ∧
      Tendsto (fun n : ℕ =>
          oddQuot kappa ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ) (trueProfile ψ Hc α n)
              (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
            / oddQuot kappa ((pc : ℝ) : ℂ) (trueProfile ψ Hc α n) 0)
        atTop (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) := by
  have hpos : (0 : ℝ) < 2 * kappa := by linarith
  have h2ne : iteratedDeriv 2 f (tau : ℂ) ≠ 0 := by
    rw [h2]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  obtain ⟨ψ, κ, hκv, _, hψa, hψ0, hψ1, heq, _⟩ := exists_morse_inverse hf hm h1 h2ne
  have hκ : κ = (kappa : ℂ) := by rw [hκv, h2]; push_cast; ring
  exact ⟨ψ, hψa, hψ0, hψ1, by rw [← hκ]; exact heq,
    tendsto_trueProfileEdgeRatio hpc htau hkappa α hlam hψa hψ0 hψ1 hH hH0⟩

/-- **Non-vacuity.**  The hypothesis package is satisfiable: the linear
coordinate `ψ(w) = τ + w` and the constant weight meet every condition, so the
limit is a statement about a nonempty class. -/
theorem tendsto_trueProfileEdgeRatio_linear {pc tau kappa : ℝ}
    (hpc : 0 < pc) (htau : 0 < tau) (hkappa : 0 < kappa) (α : ℤ) {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun n : ℕ =>
        oddQuot kappa ((pc - lam / (n : ℝ) ^ 2 : ℝ) : ℂ)
            (trueProfile (fun w => (tau : ℂ) + w) (fun _ => 1) α n)
            (((edgeHeight pc kappa lam n : ℝ) : ℂ) * Complex.I)
          / oddQuot kappa ((pc : ℝ) : ℂ)
            (trueProfile (fun w => (tau : ℂ) + w) (fun _ => 1) α n) 0)
      atTop (nhds ((Real.sinc (edgeArg (scaleConst pc tau (2 * kappa)) lam) : ℝ) : ℂ)) := by
  have hd : deriv (fun w : ℂ => (tau : ℂ) + w) 0 = 1 := by
    simp
  exact tendsto_trueProfileEdgeRatio hpc htau hkappa α hlam
    (analyticAt_const.add analyticAt_id) (by simp) hd analyticAt_const one_ne_zero

/-! ### The critical value

`eq:weighted-critical` for the same profile.  Differentiating
`Φ_n = ψ'ψ^{-N_n}H(ψ,p)` at `0` and dividing by `−2κp_c` gives the removable
value of the divided difference, and the paper's `β_H` of `eq:weighted-beta` is
what is left after `N_n = n + α` is split off.  The weight enters through
`H'(0)/H(0)`, which is the paper's `∂_tH(τ,p_c)/H(τ,p_c)` *because* the chart has
`p'(0) = 0` (`deriv_paramChart_zero`), so the `∂_p` term drops. -/

/-- **Paper §5 `lem:weighted-divdiff`.**  The chart is critical at `0`:
`p'(0) = 0`.  This is what makes the composite weight's derivative at `0` the
paper's `∂_tH(τ,p_c)`, with no `∂_p` contribution. -/
@[simp] theorem deriv_paramChart_zero {pc kappa : ℝ} (hpc : pc ≠ 0) :
    deriv (paramChart pc kappa) 0 = 0 := by
  have hpcC : (pc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpc
  have hden : HasDerivAt (fun w : ℂ => (pc : ℂ)⁻¹ - (kappa : ℂ) * w ^ 2) 0 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℂ)).const_mul ((kappa : ℂ))).const_sub ((pc : ℂ)⁻¹)
    simpa using h
  have hne : ((pc : ℂ)⁻¹ - (kappa : ℂ) * (0 : ℂ) ^ 2) ≠ 0 := by
    simpa using inv_ne_zero hpcC
  have h := (hasDerivAt_const (0 : ℂ) (1 : ℂ)).div hden hne
  simp only [zero_mul, mul_zero, sub_zero, zero_div] at h
  exact h.deriv

/-- **Paper §5, the derivative at the critical point.**  Differentiating
`Φ_n(w) = ψ'(w)ψ(w)^{-N_n}H(ψ(w),p(w))` at `0`, with `ψ(0) = τ` and `ψ'(0) = 1`:
`Φ_n'(0) = τ^{-N_n}(ψ''(0)H(0) − (N_n/τ)H(0) + H'(0))`. -/
theorem hasDerivAt_trueProfile_zero {ψ Hc : ℂ → ℂ} {τ : ℝ} (hτ : 0 < τ) (α : ℤ) (n : ℕ)
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = (τ : ℂ)) (hψ1 : deriv ψ 0 = 1)
    (hH : AnalyticAt ℂ Hc 0) :
    HasDerivAt (trueProfile ψ Hc α n)
      ((τ : ℂ) ^ (-((n : ℤ) + α)) *
        (deriv (deriv ψ) 0 * Hc 0
          - ((((n : ℤ) + α : ℤ) : ℂ) / (τ : ℂ)) * Hc 0 + deriv Hc 0)) 0 := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hψne : ψ 0 ≠ 0 := by rw [hψ0]; exact hτC
  have hψ' : HasDerivAt ψ 1 0 := hψ1 ▸ hψ.differentiableAt.hasDerivAt
  have hd2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) 0) 0 := hψ.deriv.differentiableAt.hasDerivAt
  have hHd : HasDerivAt Hc (deriv Hc 0) 0 := hH.differentiableAt.hasDerivAt
  have hzp : HasDerivAt (fun w => ψ w ^ (-((n : ℤ) + α)))
      ((-((n : ℤ) + α) : ℤ) * ψ 0 ^ ((-((n : ℤ) + α)) - 1) * 1) 0 :=
    (hasDerivAt_zpow _ (ψ 0) (Or.inl hψne)).comp 0 hψ'
  have hprod := (hd2.mul hzp).mul hHd
  simp only [Pi.mul_apply, hψ0, hψ1] at hprod
  have hval :
      (deriv (deriv ψ) 0 * (τ : ℂ) ^ (-((n : ℤ) + α))
          + 1 * ((((-((n : ℤ) + α)) : ℤ) : ℂ) * (τ : ℂ) ^ (-((n : ℤ) + α) - 1) * 1)) * Hc 0
        + 1 * (τ : ℂ) ^ (-((n : ℤ) + α)) * deriv Hc 0
      = (τ : ℂ) ^ (-((n : ℤ) + α)) * (deriv (deriv ψ) 0 * Hc 0
          - ((((n : ℤ) + α : ℤ) : ℂ) / (τ : ℂ)) * Hc 0 + deriv Hc 0) := by
    rw [zpow_sub₀ hτC, zpow_one]
    push_cast
    field_simp
    ring
  rw [hval] at hprod
  exact hprod

/-- **Paper §5 `eq:weighted-critical` and `eq:weighted-beta`, for the paper's own
profile.**  The removable value of the weighted divided difference at the critical
point is
`Q_n(0) = H(τ,p_c)(n + β_H)/(κ p_c τ^{N_n+1})`,
with `β_H = α − τψ''(0) − τH'(0)/H(0)` — the paper's shift in the form
`eq:weighted-beta` states first.  `MorseShift.betaWeighted_eq_of_morse` identifies
`−τψ''(0)` with `τf'''(τ)/(3f''(τ))`, so this constant is also the second form and
is `CriticalConstants.betaWeighted`. -/
theorem oddQuot_trueProfile_zero {ψ Hc : ℂ → ℂ} {τ pc kappa : ℝ} (hτ : 0 < τ)
    (hpc : pc ≠ 0) (hkappa : kappa ≠ 0) (α : ℤ) (n : ℕ)
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = (τ : ℂ)) (hψ1 : deriv ψ 0 = 1)
    (hH : AnalyticAt ℂ Hc 0) (hH0 : Hc 0 ≠ 0) :
    oddQuot kappa ((pc : ℝ) : ℂ) (trueProfile ψ Hc α n) 0
      = Hc 0 / ((kappa : ℂ) * (pc : ℂ) * (τ : ℂ) ^ ((n : ℤ) + α + 1))
        * ((n : ℂ) + ((α : ℂ) - (τ : ℂ) * deriv (deriv ψ) 0
            - (τ : ℂ) * (deriv Hc 0 / Hc 0))) := by
  have hτC : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hpcC : (pc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpc
  have hkC : ((kappa : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hkappa
  rw [oddQuot_zero, (hasDerivAt_trueProfile_zero hτ α n hψ hψ0 hψ1 hH).deriv]
  have hsplit : (τ : ℂ) ^ ((n : ℤ) + α + 1)
      = ((τ : ℂ) ^ (-((n : ℤ) + α)))⁻¹ * (τ : ℂ) := by
    rw [← zpow_neg, neg_neg, zpow_add₀ hτC, zpow_one]
  have hzne : (τ : ℂ) ^ (-((n : ℤ) + α)) ≠ 0 := zpow_ne_zero _ hτC
  rw [hsplit]
  push_cast
  field_simp
  ring

end ExtSinc
