/-
# The Morse inverse's second coefficient, and the two forms of the phase shift

`../shields-2026-exterior-sinc-hierarchies.tex`, §5 `lem:weighted-divdiff`,
`eq:weighted-beta`.

The paper states the weighted phase shift twice:
\[
  \beta_H = \alpha - \tau\psi''(0) - \tau\frac{\partial_tH(\tau,p_c)}{H(\tau,p_c)}
          = \alpha + \frac{\tau f'''(\tau)}{3f''(\tau)}
            - \tau\frac{\partial_tH(\tau,p_c)}{H(\tau,p_c)}.
\]
`TrueProfile.oddQuot_trueProfile_zero` proves `eq:weighted-critical` in the first
form, whose only input is the Morse normalization.  The second form is the same
constant expressed through `f`, and the two agree because
\[
  \psi''(0) = -\frac{f'''(\tau)}{3f''(\tau)}.
\]

That identity is what the Morse relation gives on its third derivative.
Differentiating `f(ψ(w)) = m + κw²` once yields `f'(ψ)ψ' = 2κw`; twice,
`f''(ψ)(ψ')² + f'(ψ)ψ'' = 2κ`; a third time and evaluated at `0`, where
`ψ(0) = τ`, `ψ'(0) = 1` and `f'(τ) = 0`, the `ψ'''` term is killed by `f'(τ) = 0`
and what is left is `f'''(τ) + 3f''(τ)ψ''(0) = 0`.  The second derivative of the
right side is the constant `2κ`, so its third is zero — which is why no curvature
term survives.

The Morse relation holds only near `0`, so each differentiation is taken through
`Filter.EventuallyEq.deriv`: an identity on a neighborhood has an identity of
derivatives on a neighborhood, and only the last step is evaluated at the point.
Analyticity of `f` and `ψ` supplies the differentiability at every nearby point
that each step consumes.

Sorry-free and axiom-clean.
-/
import ExtSinc.Morse
import ExtSinc.CriticalConstants

open Filter Topology

namespace ExtSinc

variable {f ψ : ℂ → ℂ} {τ m κ : ℂ}

/-- **Paper §5 `eq:weighted-beta`.**  The third-derivative relation carried by the
Morse coordinate: `f'''(τ) + 3f''(τ)ψ''(0) = 0`.

The hypotheses are exactly what `Morse.exists_morse_inverse` returns, plus
analyticity of `f` at `τ` and the critical-point condition `f'(τ) = 0`. -/
theorem morse_deriv3_relation (hf : AnalyticAt ℂ f τ) (hψ : AnalyticAt ℂ ψ 0)
    (hψ0 : ψ 0 = τ) (hψ1 : deriv ψ 0 = 1) (h1 : deriv f τ = 0)
    (heq : ∀ᶠ w in 𝓝 (0 : ℂ), f (ψ w) = m + κ * w ^ 2) :
    deriv (deriv (deriv f)) τ + 3 * deriv (deriv f) τ * deriv (deriv ψ) 0 = 0 := by
  -- analyticity along `ψ` on a neighborhood of `0`
  have hψt : Tendsto ψ (𝓝 0) (𝓝 τ) := by
    have hc : Tendsto ψ (𝓝 0) (𝓝 (ψ 0)) := hψ.continuousAt
    rwa [hψ0] at hc
  have hnf : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ f (ψ w) := hψt.eventually hf.eventually_analyticAt
  have hnf1 : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ (deriv f) (ψ w) :=
    hψt.eventually hf.deriv.eventually_analyticAt
  have hψa : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ ψ w := hψ.eventually_analyticAt
  have hψ1a : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ (deriv ψ) w := hψ.deriv.eventually_analyticAt
  -- first differentiation: `f'(ψ)ψ' = 2κw` on a neighborhood of `0`
  have heq' : (fun w => f (ψ w)) =ᶠ[𝓝 (0 : ℂ)] fun w => m + κ * w ^ 2 := heq
  have hrhs1 : ∀ w : ℂ, deriv (fun z : ℂ => m + κ * z ^ 2) w = κ * (2 * w) := by
    intro w
    have h := ((hasDerivAt_pow 2 w).const_mul κ).const_add m
    simp
  have A1 : (fun w => deriv f (ψ w) * deriv ψ w) =ᶠ[𝓝 (0 : ℂ)] fun w : ℂ => κ * (2 * w) := by
    filter_upwards [heq'.deriv, hnf, hψa] with w hw hfw hψw
    have hchain : HasDerivAt (fun z => f (ψ z)) (deriv f (ψ w) * deriv ψ w) w :=
      hfw.differentiableAt.hasDerivAt.comp w hψw.differentiableAt.hasDerivAt
    rw [← hchain.deriv, hw, hrhs1]
  -- second differentiation: `f''(ψ)(ψ')² + f'(ψ)ψ'' = 2κ` on a neighborhood of `0`
  have hrhs2 : ∀ w : ℂ, deriv (fun z : ℂ => κ * (2 * z)) w = κ * 2 := by
    intro w
    have h := ((hasDerivAt_id w).const_mul (2 : ℂ)).const_mul κ
    simp
  have A2 : (fun w => deriv (deriv f) (ψ w) * deriv ψ w * deriv ψ w
        + deriv f (ψ w) * deriv (deriv ψ) w) =ᶠ[𝓝 (0 : ℂ)] fun _ : ℂ => κ * 2 := by
    filter_upwards [A1.deriv, hnf1, hψa, hψ1a] with w hw h1w hψw hψ1w
    have hc : HasDerivAt (fun z => deriv f (ψ z)) (deriv (deriv f) (ψ w) * deriv ψ w) w :=
      h1w.differentiableAt.hasDerivAt.comp w hψw.differentiableAt.hasDerivAt
    have hp : HasDerivAt (fun z => deriv f (ψ z) * deriv ψ z)
        (deriv (deriv f) (ψ w) * deriv ψ w * deriv ψ w
          + deriv f (ψ w) * deriv (deriv ψ) w) w :=
      hc.mul hψ1w.differentiableAt.hasDerivAt
    rw [← hp.deriv, hw, hrhs2]
  -- third differentiation, evaluated at `0`
  have hf1τ : AnalyticAt ℂ (deriv f) (ψ 0) := by rw [hψ0]; exact hf.deriv
  have hf2τ : AnalyticAt ℂ (deriv (deriv f)) (ψ 0) := by rw [hψ0]; exact hf.deriv.deriv
  have hu : HasDerivAt (fun z => deriv (deriv f) (ψ z))
      (deriv (deriv (deriv f)) (ψ 0) * deriv ψ 0) 0 :=
    hf2τ.differentiableAt.hasDerivAt.comp 0 hψ.differentiableAt.hasDerivAt
  have hs : HasDerivAt (fun z => deriv f (ψ z)) (deriv (deriv f) (ψ 0) * deriv ψ 0) 0 :=
    hf1τ.differentiableAt.hasDerivAt.comp 0 hψ.differentiableAt.hasDerivAt
  have hv : HasDerivAt (deriv ψ) (deriv (deriv ψ) 0) 0 :=
    hψ.deriv.differentiableAt.hasDerivAt
  have ht : HasDerivAt (deriv (deriv ψ)) (deriv (deriv (deriv ψ)) 0) 0 :=
    hψ.deriv.deriv.differentiableAt.hasDerivAt
  have hL := ((hu.mul hv).mul hv).add (hs.mul ht)
  have hLfun : ((fun z => deriv (deriv f) (ψ z)) * deriv ψ * deriv ψ
        + (fun z => deriv f (ψ z)) * deriv (deriv ψ))
      = fun w => deriv (deriv f) (ψ w) * deriv ψ w * deriv ψ w
          + deriv f (ψ w) * deriv (deriv ψ) w := rfl
  rw [hLfun] at hL
  have hzero := A2.deriv_eq (x := 0)
  rw [hL.deriv, deriv_const] at hzero
  simp only [Pi.mul_apply, hψ0, hψ1, h1] at hzero
  linear_combination hzero

/-- **Paper §5 `eq:weighted-beta`, the second form.**  `ψ''(0) = −f'''(τ)/(3f''(τ))`
at a quadratic critical point. -/
theorem morse_deriv2_eq (hf : AnalyticAt ℂ f τ) (hψ : AnalyticAt ℂ ψ 0)
    (hψ0 : ψ 0 = τ) (hψ1 : deriv ψ 0 = 1) (h1 : deriv f τ = 0)
    (h2 : deriv (deriv f) τ ≠ 0)
    (heq : ∀ᶠ w in 𝓝 (0 : ℂ), f (ψ w) = m + κ * w ^ 2) :
    deriv (deriv ψ) 0 = -(deriv (deriv (deriv f)) τ / (3 * deriv (deriv f) τ)) := by
  have h := morse_deriv3_relation hf hψ hψ0 hψ1 h1 heq
  field_simp
  linear_combination h

/-- **Paper §5 `eq:weighted-beta`, the two forms agree.**  The shift written with
`ψ''(0)` is `CriticalConstants.betaWeighted` written with `f''(τ)` and `f'''(τ)`,
so `TrueProfile.oddQuot_trueProfile_zero`'s constant is the paper's `β_H` in both
of the forms `eq:weighted-beta` gives it. -/
theorem betaWeighted_eq_of_morse (a dHratio : ℂ) (hf : AnalyticAt ℂ f τ)
    (hψ : AnalyticAt ℂ ψ 0) (hψ0 : ψ 0 = τ) (hψ1 : deriv ψ 0 = 1) (h1 : deriv f τ = 0)
    (h2 : deriv (deriv f) τ ≠ 0)
    (heq : ∀ᶠ w in 𝓝 (0 : ℂ), f (ψ w) = m + κ * w ^ 2) :
    a - τ * deriv (deriv ψ) 0 - τ * dHratio
      = betaWeighted a τ (deriv (deriv f) τ) (deriv (deriv (deriv f)) τ) dHratio := by
  rw [betaWeighted, morse_deriv2_eq hf hψ hψ0 hψ1 h1 h2 heq]
  field_simp
  ring

end ExtSinc
