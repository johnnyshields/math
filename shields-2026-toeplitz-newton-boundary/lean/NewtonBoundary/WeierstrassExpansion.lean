/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.PacketConstruction
import Mathlib.Analysis.Complex.TaylorSeries

/-!
# `eq:appNF-W`: the Weierstrass polynomial expanded in the parameter

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`),
`eq:appNF-W`:

> `W(x, \mathbf u) = x^r + \sum_{j<r}\sum_{\boldsymbol\kappa\ne 0}
>   a_{j,\boldsymbol\kappa}\,x^j\mathbf u^{\boldsymbol\kappa}`

`PacketConstruction.PacketFamily.exists_weierstrass` produces `W` with coefficients *continuous*
in the parameter, over any topological parameter space.  Expanding them into monomials needs
more: analyticity.  At **one** parameter that is available and this file supplies it —
`exists_weierstrass_expansion` gives the coefficients as convergent power series
`c_j(u) = \sum_\kappa a_{j,\kappa}u^\kappa` on a disc about the base point, which is `eq:appNF-W`
with `d = 1`.  The coefficients are the Taylor coefficients, `a_{j,\kappa} =
\partial_u^\kappa c_j(0)/\kappa!`, so `eq:appNF-balance` and the face `\mathcal F_D(\boldsymbol
\mu)` are statements about explicit numbers.

That covers the paper's own applications, which run along one-parameter objects: the weighted
scaling `eq:appNF-weighted-scaling` is a one-parameter group, `eq:appNF-regular-path` is a path,
and the order bookkeeping `eq:appNF-adapted-orders` that `prop:app-Newton-completeness` consumes
is one-parameter and is proved in `AdaptedOrders`.

**What `d > 1` still needs, measured.**  `Shields.exists_differentiableOn_analytic_preparation`
is stated for one complex parameter, and the several-parameter case would need the coefficients
to be *jointly* analytic — separate holomorphy plus continuity is what the contour
representation delivers, and promoting that to joint analyticity is Osgood's lemma.  At
`8e45b05` Mathlib has **no Osgood, no Hartogs and no polydisc**; `torusIntegral` exists but is
not connected to any several-variable Cauchy formula or power series.  So the monomial expansion
in several parameters, and with it the Newton polyhedron of `thm:Newton-face`'s geometric half,
is the one genuinely missing primitive rather than a statement to assemble.

Sorry-free.
-/

open Complex Metric Filter Polynomial

namespace NewtonBoundary

namespace PacketFamily

variable (F : PacketFamily ℂ)

/-- **`eq:appNF-W` at one parameter.**  On an open set of parameters over which the family is
regular along the contour, the Weierstrass polynomial of `PacketFamily.exists_weierstrass` has
coefficients given by convergent power series in the parameter — the appendix's
`a_{j,\boldsymbol\kappa}` at `d = 1`, as Taylor coefficients at the base point. -/
theorem exists_weierstrass_expansion {U : Set ℂ} (hU : IsOpen U) {u₀ : ℂ} {ρ₀ : ℝ}
    (hball : ball u₀ ρ₀ ⊆ U)
    (hlogh : ∀ θ : ℝ, DifferentiableOn ℂ
      (fun u => deriv (F.Q u) (circleMap F.τ F.rV θ) / F.Q u (circleMap F.τ F.rV θ)) U) :
    ∃ W : ℂ → Polynomial ℂ, (∀ u, (W u).Monic) ∧ (∀ u, (W u).natDegree = F.r) ∧
      (∀ u, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall F.τ F.rV) ∧
        (∀ z ∈ closedBall F.τ F.rV, g z ≠ 0) ∧ ∀ z, F.Q u z = (W u).eval z * g z) ∧
      ∀ j : ℕ, ∀ u ∈ ball u₀ ρ₀,
        HasSum (fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (u - u₀) ^ k •
          iteratedDeriv k (fun v => (W v).coeff j) u₀) ((W u).coeff j) := by
  obtain ⟨W, hmon, hdeg, hfac, hdiff⟩ :=
    Shields.exists_differentiableOn_analytic_preparation hU F.hrV
      (fun u => (F.hQ u).mono (F.toHypothesis u).disc_subset)
      (fun u => (F.toHypothesis u).ne_zero_on_sphere) F.hlog hlogh F.hcount
  refine ⟨W, hmon, hdeg, hfac, fun j u hu => ?_⟩
  exact Complex.hasSum_taylorSeries_on_ball ((hdiff j).mono hball) hu

/-- The monomial coefficients themselves: `a_{j,κ}` of `eq:appNF-W`, at `d = 1`. -/
noncomputable def weierstrassCoeff (W : ℂ → Polynomial ℂ) (u₀ : ℂ) (j k : ℕ) : ℂ :=
  (Nat.factorial k : ℂ)⁻¹ * iteratedDeriv k (fun v => (W v).coeff j) u₀

/-- `eq:appNF-W` in the paper's shape: each coefficient of `W` is the sum of its monomials. -/
theorem coeff_eq_tsum_weierstrassCoeff {W : ℂ → Polynomial ℂ} {u₀ : ℂ} {ρ₀ : ℝ}
    (hsum : ∀ j : ℕ, ∀ u ∈ ball u₀ ρ₀,
      HasSum (fun k : ℕ => (Nat.factorial k : ℂ)⁻¹ • (u - u₀) ^ k •
        iteratedDeriv k (fun v => (W v).coeff j) u₀) ((W u).coeff j))
    (j : ℕ) {u : ℂ} (hu : u ∈ ball u₀ ρ₀) :
    (W u).coeff j = ∑' k : ℕ, weierstrassCoeff W u₀ j k * (u - u₀) ^ k := by
  refine ((hsum j u hu).tsum_eq).symm.trans (tsum_congr fun k => ?_)
  simp only [weierstrassCoeff, smul_eq_mul]
  ring

end PacketFamily

end NewtonBoundary
