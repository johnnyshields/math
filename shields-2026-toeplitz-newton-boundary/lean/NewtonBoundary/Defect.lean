import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Common

/-!
# The first strict Toeplitz defect

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, §4 «Möbius collapse and the
point-to-band opening» (`sec:mobius-opening`), `thm:square-root-opening`
(`eq:defect-power-sums`, `eq:defect-exact-transverse`, `eq:defect-mass`,
`eq:width-defect`) and `lem:mobius-quadratic-packet` (`eq:mobius-p0-r`).

Proved here:

* `expSeries₃_taylor` — the coefficients `expCoeff₁`, `expCoeff₂`, `expCoeff₃` are the
  third-order Taylor coefficients at `0` of `t ↦ exp(c₁t + c₂t² + c₃t³)`, computed from
  `Real.exp` by three differentiations.
* `expCoeff_of_normalized`, `defect_expCoeff`, `defect_expCoeff_of_normalized` — the
  passage from the coefficients of `log D` to those of `D` and back to the defect
  `eq:mobius-defect`: at `d₁ = c₁ = 1` this is `𝔡 = c₂² - c₃ + 1/12`, which is
  `eq:defect-power-sums`.
* `mobius_radius_sq` — the second equality of `eq:mobius-p0-r`, the two forms of `r²`.
* `defect_exact_transverse` — `eq:defect-exact-transverse`, the exact five-term
  expansion of the defect along a transverse approach.
* `defect_mass_bound` — `eq:defect-mass` with an explicit constant,
  `|𝔡 - α₁β₁E| ≤ (5/4)E²`, under the residual bounds `A₂ ≤ E_A²`, `C₂ ≤ E_C²`,
  `A₃ ≤ E_A³`, `C₃ ≤ E_C³`.  The five error terms are bounded one at a time by
  `defect_error_dominant`, `defect_error_pure`, `defect_error_cross`,
  `defect_error_square` and `defect_error_cubic`.
* `four_sqrt_defect`, `width_sq_of_variance` — the two algebraic steps of
  `eq:width-defect`: the gauge factor `d₁²` coming out of the square root, and the
  passage from the arcsine variance `Var/(w/2)² = 1/2` together with `Var = 2𝔡` to
  `w² = 16𝔡`.
* `defect_crossed`, `four_sqrt_quarter_sq` — on the crossed family
  `eq:crossed-unfolding` the width law holds with equality: `𝔡 = h_ε²/4` exactly, and
  `4√(h²/4) = 2h`.

**Scope.** Only the algebra is here.  The analytic content of §4 is not formalized: the
quadratic normal form `eq:mobius-raw-normal-form` and the escape rate
`eq:mobius-edge-expansion` of `lem:mobius-quadratic-packet`, the phase estimate
`eq:mobius-root-phase-estimate`, the weak convergence to the arcsine law
`eq:arcsine-limit`, and the variance identity `Var(μ_f) = 2𝔡`, which is imported from
the reconstruction companion and enters `width_sq_of_variance` as a hypothesis.
`defect_mass_bound` is the exact-`E` inequality behind `eq:defect-mass`, not the limit
`𝔡 ∼ α_*β_*E`.  That the residual sums satisfy `A₂ ≤ E_A²` and its three companions is
arithmetic on the individual residual parameters and is assumed here, not derived.

Sorry-free.
-/

namespace NewtonBoundary

/-! ### The defect and the coefficients of the symbol -/

/-- `eq:mobius-defect`: the first strict Toeplitz defect of a symbol with Taylor
coefficients `d₁, d₂, d₃`. -/
noncomputable def defect (d₁ d₂ d₃ : ℝ) : ℝ := (d₂ ^ 2 - d₁ * d₃) / d₁ ^ 4

/-- The truncated series `c₁t + c₂t² + c₃t³` of `log D`. -/
noncomputable def logSeries₃ (c : ℕ → ℝ) (t : ℝ) : ℝ := c 1 * t + c 2 * t ^ 2 + c 3 * t ^ 3

/-- `exp` of the truncated series of `log D`.  Its third-order Taylor coefficients are
`expCoeff₁`, `expCoeff₂`, `expCoeff₃`; see `expSeries₃_taylor`. -/
noncomputable def expSeries₃ (c : ℕ → ℝ) (t : ℝ) : ℝ := Real.exp (logSeries₃ c t)

/-- `d₁` in terms of the coefficients `c` of `log D`. -/
noncomputable def expCoeff₁ (c : ℕ → ℝ) : ℝ := c 1

/-- `d₂` in terms of the coefficients `c` of `log D`. -/
noncomputable def expCoeff₂ (c : ℕ → ℝ) : ℝ := c 2 + c 1 ^ 2 / 2

/-- `d₃` in terms of the coefficients `c` of `log D`. -/
noncomputable def expCoeff₃ (c : ℕ → ℝ) : ℝ := c 3 + c 1 * c 2 + c 1 ^ 3 / 6

/-! ### The coefficients are the Taylor coefficients of `Real.exp`

Three differentiations of `t ↦ exp(c₁t + c₂t² + c₃t³)`.  Writing `g` for the exponent,
the successive derivatives are `g'`, `(g')² + g''` and `(g')³ + 3g'g'' + g'''` times the
exponential, and at `t = 0` these are `c₁`, `c₁² + 2c₂` and `c₁³ + 6c₁c₂ + 6c₃`. -/

/-- The derivative of the truncated series of `log D`. -/
theorem hasDerivAt_logSeries₃ (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (logSeries₃ c) (c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => c 1 * t) (c 1) t := by
    simpa using (hasDerivAt_id t).const_mul (c 1)
  have h2 := (hasDerivAt_pow 2 t).const_mul (c 2)
  have h3 := (hasDerivAt_pow 3 t).const_mul (c 3)
  exact ((h1.fun_add h2).fun_add h3).congr_deriv (by push_cast; ring)

/-- The derivative of the exponent's derivative, `g'' = 2c₂ + 6c₃t`. -/
theorem hasDerivAt_logSeries₃_deriv (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2) (2 * c 2 + 6 * c 3 * t) t := by
  have h0 : HasDerivAt (fun _ : ℝ => c 1) 0 t := hasDerivAt_const t (c 1)
  have h1 : HasDerivAt (fun t : ℝ => 2 * c 2 * t) (2 * c 2) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * c 2)
  have h2 := (hasDerivAt_pow 2 t).const_mul (3 * c 3)
  exact ((h0.fun_add h1).fun_add h2).congr_deriv (by push_cast; ring)

theorem hasDerivAt_expSeries₃ (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (expSeries₃ c)
      (Real.exp (logSeries₃ c t) * (c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2)) t :=
  (hasDerivAt_logSeries₃ c t).exp

theorem deriv_expSeries₃ (c : ℕ → ℝ) :
    deriv (expSeries₃ c) =
      fun t => Real.exp (logSeries₃ c t) * (c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2) :=
  funext fun t => (hasDerivAt_expSeries₃ c t).deriv

theorem hasDerivAt_deriv_expSeries₃ (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (logSeries₃ c t) * (c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2))
      (Real.exp (logSeries₃ c t) *
        ((c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2) ^ 2 + (2 * c 2 + 6 * c 3 * t))) t := by
  exact (((hasDerivAt_logSeries₃ c t).exp).fun_mul
    (hasDerivAt_logSeries₃_deriv c t)).congr_deriv (by ring)

theorem deriv2_expSeries₃ (c : ℕ → ℝ) :
    deriv (deriv (expSeries₃ c)) =
      fun t => Real.exp (logSeries₃ c t) *
        ((c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2) ^ 2 + (2 * c 2 + 6 * c 3 * t)) := by
  rw [deriv_expSeries₃]
  exact funext fun t => (hasDerivAt_deriv_expSeries₃ c t).deriv

theorem hasDerivAt_deriv2_expSeries₃ (c : ℕ → ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (logSeries₃ c t) *
        ((c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2) ^ 2 + (2 * c 2 + 6 * c 3 * t)))
      (Real.exp (logSeries₃ c t) *
        ((c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2) ^ 3
          + 3 * (c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2) * (2 * c 2 + 6 * c 3 * t) + 6 * c 3)) t := by
  have h0 : HasDerivAt (fun _ : ℝ => 2 * c 2) 0 t := hasDerivAt_const t (2 * c 2)
  have h1 : HasDerivAt (fun t : ℝ => 6 * c 3 * t) (6 * c 3) t := by
    simpa using (hasDerivAt_id t).const_mul (6 * c 3)
  have hq := ((hasDerivAt_logSeries₃_deriv c t).fun_pow 2).fun_add (h0.fun_add h1)
  exact (((hasDerivAt_logSeries₃ c t).exp).fun_mul hq).congr_deriv (by push_cast; ring)

theorem deriv3_expSeries₃ (c : ℕ → ℝ) :
    deriv (deriv (deriv (expSeries₃ c))) =
      fun t => Real.exp (logSeries₃ c t) *
        ((c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2) ^ 3
          + 3 * (c 1 + 2 * c 2 * t + 3 * c 3 * t ^ 2) * (2 * c 2 + 6 * c 3 * t) + 6 * c 3) := by
  rw [deriv2_expSeries₃]
  exact funext fun t => (hasDerivAt_deriv2_expSeries₃ c t).deriv

/-- `expCoeff₁`, `expCoeff₂` and `expCoeff₃` are the Taylor coefficients at `0`, to third
order, of `t ↦ exp(c₁t + c₂t² + c₃t³)`.  This is what makes them the coefficients `d₁`,
`d₂`, `d₃` of the symbol `D = exp(∑ cᵣ tʳ)` used in `thm:square-root-opening`, rather
than three definitions asserted to be so. -/
theorem expSeries₃_taylor (c : ℕ → ℝ) :
    expSeries₃ c 0 = 1 ∧
      deriv (expSeries₃ c) 0 = expCoeff₁ c ∧
      deriv (deriv (expSeries₃ c)) 0 / 2 = expCoeff₂ c ∧
      deriv (deriv (deriv (expSeries₃ c))) 0 / 6 = expCoeff₃ c := by
  have h0 : logSeries₃ c 0 = 0 := by simp [logSeries₃]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [expSeries₃, h0]
  · rw [deriv_expSeries₃]
    simp [h0, expCoeff₁]
  · rw [deriv2_expSeries₃]
    simp only [h0, Real.exp_zero, one_mul, expCoeff₂]
    ring
  · rw [deriv3_expSeries₃]
    simp only [h0, Real.exp_zero, one_mul, expCoeff₃]
    ring

/-! ### `eq:defect-power-sums` -/

/-- The three displayed coefficient identities of the proof of `thm:square-root-opening`:
on the normalized slice `eq:normalized-slice`, where `d₁ = c₁ = 1`, the symbol has
`d₂ = c₂ + 1/2` and `d₃ = c₃ + c₂ + 1/6`. -/
theorem expCoeff_of_normalized {c : ℕ → ℝ} (h : c 1 = 1) :
    expCoeff₁ c = 1 ∧ expCoeff₂ c = c 2 + 1 / 2 ∧ expCoeff₃ c = c 3 + c 2 + 1 / 6 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [expCoeff₁, expCoeff₂, expCoeff₃, h] <;> norm_num

/-- The defect `eq:mobius-defect` in terms of the coefficients of `log D`, before the
gauge `d₁ = 1` of `eq:normalized-slice` is imposed. -/
theorem defect_expCoeff {c : ℕ → ℝ} (h : c 1 ≠ 0) :
    defect (expCoeff₁ c) (expCoeff₂ c) (expCoeff₃ c) =
      (c 2 ^ 2 - c 1 * c 3 + c 1 ^ 4 / 12) / c 1 ^ 4 := by
  simp only [defect, expCoeff₁, expCoeff₂, expCoeff₃]
  field_simp
  ring

/-- `eq:defect-power-sums`: on the normalized slice `eq:normalized-slice` the defect is
`𝔡 = c₂² - c₃ + 1/12`. -/
theorem defect_expCoeff_of_normalized {c : ℕ → ℝ} (h : c 1 = 1) :
    defect (expCoeff₁ c) (expCoeff₂ c) (expCoeff₃ c) = c 2 ^ 2 - c 3 + 1 / 12 := by
  rw [defect_expCoeff (by rw [h]; norm_num), h]
  norm_num

/-! ### `eq:mobius-p0-r` -/

/-- The second equality of `eq:mobius-p0-r`: the packet radius of
`lem:mobius-quadratic-packet` has the two forms
`(α₁ + E_A)β₁E_C + (β₁ + E_C)α₁E_A = α₁β₁E + (1-E)E_A E_C`. -/
theorem mobius_radius_sq {α₁ β₁ EA EC E : ℝ} (hE : E = EA + EC) (hs : α₁ + β₁ = 1 - E) :
    (α₁ + EA) * β₁ * EC + (β₁ + EC) * α₁ * EA = α₁ * β₁ * E + (1 - E) * EA * EC := by
  subst hE
  linear_combination EA * EC * hs

/-! ### `eq:defect-exact-transverse` -/

/-- `eq:defect-exact-transverse`: substituting the power sums
`c₂ = (β₁² - α₁² + C₂ - A₂)/2` and `c₃ = (α₁³ + β₁³ + A₃ + C₃)/3` into
`eq:defect-power-sums`, together with `α₁ + β₁ = 1 - E` of `eq:residual-mass`, gives an
exact five-term identity for the defect.  The parameter-free part is
`3S⁴ - 4S³ + 1 = (1-S)²(3S² + 2S + 1)` at `S = α₁ + β₁`. -/
theorem defect_exact_transverse {α₁ β₁ E A₂ C₂ A₃ C₃ c₂ c₃ : ℝ}
    (hc₂ : c₂ = (β₁ ^ 2 - α₁ ^ 2 + C₂ - A₂) / 2)
    (hc₃ : c₃ = (α₁ ^ 3 + β₁ ^ 3 + A₃ + C₃) / 3)
    (hs : α₁ + β₁ = 1 - E) :
    c₂ ^ 2 - c₃ + 1 / 12 =
      α₁ * β₁ * (1 - E) * E
        + E ^ 2 * (3 * (1 - E) ^ 2 + 2 * (1 - E) + 1) / 12
        + (β₁ ^ 2 - α₁ ^ 2) * (C₂ - A₂) / 2
        + (C₂ - A₂) ^ 2 / 4
        - (A₃ + C₃) / 3 := by
  have hE : E = 1 - α₁ - β₁ := by linarith
  subst hc₂
  subst hc₃
  subst hE
  ring

/-! ### `eq:defect-mass`

The five terms of `eq:defect-exact-transverse`, after the linear part `α₁β₁E` is removed,
bounded one at a time.  The constant of `defect_mass_bound` is the sum of the five
constants on the side where they reinforce. -/

/-- `α₁β₁E² ≤ E²/4`: on the slice `α₁ + β₁ = 1 - E` with `α₁, β₁ ≥ 0` and `E ≥ 0`, so
`4α₁β₁ ≤ (α₁+β₁)² = (1-E)² ≤ 1`. -/
theorem defect_error_dominant {α₁ β₁ E : ℝ} (hα : 0 ≤ α₁) (hβ : 0 ≤ β₁) (hE : 0 ≤ E)
    (hs : α₁ + β₁ = 1 - E) : 0 ≤ α₁ * β₁ * E ^ 2 ∧ α₁ * β₁ * E ^ 2 ≤ E ^ 2 / 4 := by
  refine ⟨by positivity, ?_⟩
  have hE1 : E ≤ 1 := by linarith
  have hprod : α₁ * β₁ ≤ 1 / 4 := by
    nlinarith [sq_nonneg (α₁ - β₁), mul_nonneg hE (by linarith : (0:ℝ) ≤ 1 - E)]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 / 4 - α₁ * β₁) (sq_nonneg E)]

/-- The parameter-free term of `eq:defect-exact-transverse` lies in `[0, E²/2]` for
`0 ≤ E ≤ 1`, since `3S² + 2S + 1 ≤ 6` for `S = 1 - E ∈ [0,1]`. -/
theorem defect_error_pure {E : ℝ} (hE : 0 ≤ E) (hE1 : E ≤ 1) :
    0 ≤ E ^ 2 * (3 * (1 - E) ^ 2 + 2 * (1 - E) + 1) / 12 ∧
      E ^ 2 * (3 * (1 - E) ^ 2 + 2 * (1 - E) + 1) / 12 ≤ E ^ 2 / 2 := by
  constructor
  · have h : 0 ≤ 3 * (1 - E) ^ 2 + 2 * (1 - E) + 1 := by nlinarith [sq_nonneg (1 - E)]
    positivity
  · nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hE hE) hE) (by linarith : (0:ℝ) ≤ 8 - 3 * E)]

/-- The cross term of `eq:defect-exact-transverse` is bounded by `E²/2`: the first factor
lies in `[-1,1]` and the second in `[-E², E²]` by `A₂ ≤ E_A² ≤ E²` and `C₂ ≤ E_C² ≤ E²`. -/
theorem defect_error_cross {α₁ β₁ E A₂ C₂ : ℝ} (hα : 0 ≤ α₁) (hβ : 0 ≤ β₁) (hα1 : α₁ ≤ 1)
    (hβ1 : β₁ ≤ 1) (hA₂ : 0 ≤ A₂) (hC₂ : 0 ≤ C₂) (hA₂' : A₂ ≤ E ^ 2) (hC₂' : C₂ ≤ E ^ 2) :
    -(E ^ 2 / 2) ≤ (β₁ ^ 2 - α₁ ^ 2) * (C₂ - A₂) / 2 ∧
      (β₁ ^ 2 - α₁ ^ 2) * (C₂ - A₂) / 2 ≤ E ^ 2 / 2 := by
  have hx1 : β₁ ^ 2 - α₁ ^ 2 ≤ 1 := by nlinarith
  have hx2 : -1 ≤ β₁ ^ 2 - α₁ ^ 2 := by nlinarith
  have hy1 : C₂ - A₂ ≤ E ^ 2 := by linarith
  have hy2 : -(E ^ 2) ≤ C₂ - A₂ := by linarith
  constructor
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (β₁ ^ 2 - α₁ ^ 2))
        (by linarith : (0:ℝ) ≤ E ^ 2 - (C₂ - A₂)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 + (β₁ ^ 2 - α₁ ^ 2))
        (by linarith : (0:ℝ) ≤ E ^ 2 + (C₂ - A₂))]
  · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - (β₁ ^ 2 - α₁ ^ 2))
        (by linarith : (0:ℝ) ≤ E ^ 2 + (C₂ - A₂)),
      mul_nonneg (by linarith : (0:ℝ) ≤ 1 + (β₁ ^ 2 - α₁ ^ 2))
        (by linarith : (0:ℝ) ≤ E ^ 2 - (C₂ - A₂))]

/-- The squared term of `eq:defect-exact-transverse` is bounded by `E²/4`, using
`|C₂ - A₂| ≤ E²` and `E ≤ 1`. -/
theorem defect_error_square {E A₂ C₂ : ℝ} (hE : 0 ≤ E) (hE1 : E ≤ 1) (hA₂ : 0 ≤ A₂)
    (hC₂ : 0 ≤ C₂) (hA₂' : A₂ ≤ E ^ 2) (hC₂' : C₂ ≤ E ^ 2) :
    0 ≤ (C₂ - A₂) ^ 2 / 4 ∧ (C₂ - A₂) ^ 2 / 4 ≤ E ^ 2 / 4 := by
  refine ⟨by positivity, ?_⟩
  have h1 : (C₂ - A₂) ^ 2 ≤ E ^ 2 * E ^ 2 := by nlinarith
  have hE2 : E ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 1 - E) (by linarith : (0:ℝ) ≤ 1 + E)]
  have h2 : E ^ 2 * E ^ 2 ≤ E ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg E) (by linarith : (0:ℝ) ≤ 1 - E ^ 2)]
  linarith

/-- The cubic term of `eq:defect-exact-transverse` is bounded by `E²/3`, using
`A₃ ≤ E_A³`, `C₃ ≤ E_C³`, `E = E_A + E_C` and `E ≤ 1`. -/
theorem defect_error_cubic {E EA EC A₃ C₃ : ℝ} (hEA : 0 ≤ EA) (hEC : 0 ≤ EC)
    (hE : E = EA + EC) (hE1 : E ≤ 1) (hA₃ : 0 ≤ A₃) (hC₃ : 0 ≤ C₃) (hA₃' : A₃ ≤ EA ^ 3)
    (hC₃' : C₃ ≤ EC ^ 3) : 0 ≤ (A₃ + C₃) / 3 ∧ (A₃ + C₃) / 3 ≤ E ^ 2 / 3 := by
  subst hE
  refine ⟨by linarith, ?_⟩
  have hcube : EA ^ 3 + EC ^ 3 ≤ (EA + EC) ^ 3 := by nlinarith [mul_nonneg hEA hEC]
  nlinarith [sq_nonneg (EA + EC)]

/-- `eq:defect-mass` in its exact-`E` form: under the residual bounds `A₂ ≤ E_A²`,
`C₂ ≤ E_C²`, `A₃ ≤ E_A³` and `C₃ ≤ E_C³` of the proof of `thm:square-root-opening`,
`𝔡 = α₁β₁E + O(E²)` holds with the explicit constant `5/4`.  That constant is the sum
`1/2 + 1/2 + 1/4` of the bounds of `defect_error_pure`, `defect_error_cross` and
`defect_error_square`, the larger of the two one-sided sums; the other is
`1/4 + 1/2 + 1/3 = 13/12` from `defect_error_dominant`, `defect_error_cross` and
`defect_error_cubic`.  The upper bounds `α₁ ≤ 1` and `β₁ ≤ 1` are not assumed: they
follow from `eq:residual-mass` and `E ≥ 0`. -/
theorem defect_mass_bound {α₁ β₁ E EA EC A₂ C₂ A₃ C₃ c₂ c₃ : ℝ}
    (hc₂ : c₂ = (β₁ ^ 2 - α₁ ^ 2 + C₂ - A₂) / 2)
    (hc₃ : c₃ = (α₁ ^ 3 + β₁ ^ 3 + A₃ + C₃) / 3)
    (hs : α₁ + β₁ = 1 - E) (hE : E = EA + EC) (hEA : 0 ≤ EA) (hEC : 0 ≤ EC) (hE1 : E ≤ 1)
    (hα : 0 ≤ α₁) (hβ : 0 ≤ β₁) (hA₂ : 0 ≤ A₂) (hA₂' : A₂ ≤ EA ^ 2) (hC₂ : 0 ≤ C₂)
    (hC₂' : C₂ ≤ EC ^ 2) (hA₃ : 0 ≤ A₃) (hA₃' : A₃ ≤ EA ^ 3) (hC₃ : 0 ≤ C₃)
    (hC₃' : C₃ ≤ EC ^ 3) :
    |c₂ ^ 2 - c₃ + 1 / 12 - α₁ * β₁ * E| ≤ 5 / 4 * E ^ 2 := by
  have hE0 : 0 ≤ E := by rw [hE]; linarith
  have hα1 : α₁ ≤ 1 := by linarith
  have hβ1 : β₁ ≤ 1 := by linarith
  have hEAE : EA ≤ E := by rw [hE]; linarith
  have hECE : EC ≤ E := by rw [hE]; linarith
  have hA₂E : A₂ ≤ E ^ 2 := le_trans hA₂' (by nlinarith)
  have hC₂E : C₂ ≤ E ^ 2 := le_trans hC₂' (by nlinarith)
  obtain ⟨b1lo, b1hi⟩ := defect_error_dominant hα hβ hE0 hs
  obtain ⟨b2lo, b2hi⟩ := defect_error_pure hE0 hE1
  obtain ⟨b3lo, b3hi⟩ := defect_error_cross hα hβ hα1 hβ1 hA₂ hC₂ hA₂E hC₂E
  obtain ⟨b4lo, b4hi⟩ := defect_error_square hE0 hE1 hA₂ hC₂ hA₂E hC₂E
  obtain ⟨b5lo, b5hi⟩ := defect_error_cubic hEA hEC hE hE1 hA₃ hC₃ hA₃' hC₃'
  have hsum : c₂ ^ 2 - c₃ + 1 / 12 - α₁ * β₁ * E =
      -(α₁ * β₁ * E ^ 2)
        + E ^ 2 * (3 * (1 - E) ^ 2 + 2 * (1 - E) + 1) / 12
        + (β₁ ^ 2 - α₁ ^ 2) * (C₂ - A₂) / 2
        + (C₂ - A₂) ^ 2 / 4
        - (A₃ + C₃) / 3 := by
    rw [defect_exact_transverse hc₂ hc₃ hs]
    ring
  rw [hsum, abs_le]
  constructor <;> linarith

/-! ### `eq:width-defect` -/

/-- The gauge factor of `eq:width-defect`: `4√𝔡 = 4√(d₂² - d₁d₃)/d₁²`, the square root of
`d₁⁴ = (d₁²)²` coming out as `d₁²`. -/
theorem four_sqrt_defect {d₁ d₂ d₃ : ℝ} (hnn : 0 ≤ d₂ ^ 2 - d₁ * d₃) :
    4 * Real.sqrt (defect d₁ d₂ d₃) = 4 * Real.sqrt (d₂ ^ 2 - d₁ * d₃) / d₁ ^ 2 := by
  have hsq : Real.sqrt (d₁ ^ 4) = d₁ ^ 2 := by
    rw [show d₁ ^ 4 = (d₁ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg d₁)]
  rw [defect, Real.sqrt_div hnn, hsq]
  ring

/-- The variance step of `eq:width-defect`, as the exact identity of which the paper's
`(p₊ - p₋)² ∼ 16𝔡` is the limit: the arcsine law on `[-1,1]` has variance `1/2`, so
`Var(μ_f)/((p₊-p₋)/2)² = 1/2`, and `Var(μ_f) = 2𝔡` gives `(p₊-p₋)² = 16𝔡`. -/
theorem width_sq_of_variance {V w d : ℝ} (hV : V = 2 * d) (hw : 0 < w)
    (hvar : V / (w / 2) ^ 2 = 1 / 2) : w ^ 2 = 16 * d := by
  have hne : (w / 2) ^ 2 ≠ 0 := by positivity
  rw [div_eq_iff hne, hV, show (w / 2) ^ 2 = w ^ 2 / 4 by ring] at hvar
  linarith

/-! ### The crossed family: `eq:width-defect` with equality -/

/-- On the crossed family the width law of `eq:width-defect` is an identity:
`4√(h²/4) = 2h`, which with `defect_crossed` gives `4√𝔡 = 2h_ε = p₊ - p₋` exactly. -/
theorem four_sqrt_quarter_sq {h : ℝ} (hh : 0 ≤ h) : 4 * Real.sqrt (h ^ 2 / 4) = 2 * h := by
  rw [show h ^ 2 / 4 = (h / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

/-- `𝔡 = h_ε²/4` on the crossed family `eq:crossed-unfolding`
`D_ε(z) = (1+αz)(1+εβz)/((1-βz)(1-εαz))`, whose `log D` has coefficients
`c₁ = α + εβ + β + εα`, `c₂ = ((β² + (εα)²) - (α² + (εβ)²))/2` and
`c₃ = ((α³ + (εβ)³) + (β³ + (εα)³))/3`, against `h_ε = 2√(εαβ)/((α+β)(1+ε))` of
`eq:mh-eps`.  This is an exact identity in `α`, `β`, `ε`, and it needs no normalization:
`defect` is invariant under `dₙ ↦ cⁿdₙ`, so its value on the unnormalized family is
already its value on the image of that family on the slice `eq:normalized-slice`. -/
theorem defect_crossed {α β ε h : ℝ} (hα : 0 < α) (hβ : 0 < β) (hε : 0 ≤ ε) {c : ℕ → ℝ}
    (hc₁ : c 1 = α + ε * β + β + ε * α)
    (hc₂ : c 2 = (β ^ 2 + (ε * α) ^ 2 - (α ^ 2 + (ε * β) ^ 2)) / 2)
    (hc₃ : c 3 = (α ^ 3 + (ε * β) ^ 3 + (β ^ 3 + (ε * α) ^ 3)) / 3)
    (hh : h = 2 * Real.sqrt (ε * α * β) / ((α + β) * (1 + ε))) :
    defect (expCoeff₁ c) (expCoeff₂ c) (expCoeff₃ c) = h ^ 2 / 4 := by
  have hD : (0:ℝ) < (α + β) * (1 + ε) := by nlinarith
  have hDne : ((α + β) * (1 + ε)) ≠ 0 := ne_of_gt hD
  have hc1ne : c 1 ≠ 0 := by rw [hc₁]; nlinarith
  have hsq : Real.sqrt (ε * α * β) ^ 2 = ε * α * β := Real.sq_sqrt (by positivity)
  have hh2 : h ^ 2 / 4 = ε * α * β / ((α + β) * (1 + ε)) ^ 2 := by
    rw [hh, div_pow, mul_pow, hsq]
    ring
  rw [defect_expCoeff hc1ne, hh2, hc₁, hc₂, hc₃]
  field_simp
  ring

end NewtonBoundary
