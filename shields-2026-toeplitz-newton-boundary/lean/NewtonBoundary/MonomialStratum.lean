/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MonomialOrder
import NewtonBoundary.StrataExhaustive

/-!
# `AdaptedStratum` from monomial data: the orders stop being hypotheses

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`),
`lem:appNF-order-strata` feeding `eq:appNF-adapted-orders`.

`AdaptedStratum` carries the orders `ρ_j`, `σ_j` and their leading values `γ_j`, `β_j` as **data**,
with `ord_c` and `ord_b` as **hypotheses**, because the paper asserted rather than proved that
order strata exist.  Along a monomial scaling they are all computed:
`MonomialStratum.toAdaptedStratum` builds the bundle from the monomial coefficients alone,
discharging six of its fields.

* `rho`, `sigma` — `paramOrder`, computed from the coefficients.
* `gam`, `bet` — `levelSum` at that order, computed.
* `ord_c`, `ord_b` — `MonomialOrder.hasOrder_scaledCoeff`, a theorem.
* `ge_c`, `ge_b` — still hypotheses: the packet-scale requirement and the minimality of `ν♯`.
* `Cb`, `R0`, `bound_b`, `summable_b` — still hypotheses: Cauchy's estimate in the `x` variable,
  which the parameter expansion says nothing about.

So what remains assumed about the orders is the **coefficient-scale inequality**, which is the
paper's own hypothesis on the path, and not their existence.  Re-reading the orders on the subset
where a leading function vanishes identically is `MonomialRestriction`, which needs no subvarieties
— `MonomialOrder.isOpen_levelSum_ne_zero` gives the generic stratum as an open set, and
`paramOrderOn` recomputes the order relative to an arbitrary set.  The recursion **terminates**,
`MonomialTermination`, by the chain condition on algebraic sets rather than by the analytic
dimension induction the paper gives in prose, and for irreducible strata the paper's bound
`\dim\Sigma \le d` is proved there too, from the Krull dimension of the coordinate ring.

Sorry-free.
-/

open Complex Filter Topology

namespace NewtonBoundary

/-- **The monomial-scaling input.**  The data `lem:appNF-order-strata` runs on, together with the
two inequalities that stay hypotheses.  Note that `ge_c` and `ge_b` are stated about the
*constructed* orders `paramOrder`, which is what makes them expressible before the bundle is
built. -/
structure MonomialStratum (d : ℕ) where
  /-- The packet degree `r = \deg P_λ`. -/
  r : ℕ
  /-- The numerator normalization `ν♯`. -/
  nu : ℕ
  /-- A truncation past `ν♯`. -/
  J : ℕ
  hJ : nu < J + 1
  /-- The weight vector of the scaling, positive as `eq:appNF-regular-path` requires. -/
  mu : Fin d → ℝ
  mu_pos : ∀ ℓ, 0 < mu ℓ
  /-- The parameter point. -/
  lam : Fin d → ℂ
  /-- The polydisc radius and the Cauchy bound on the monomial coefficients. -/
  R : ℝ
  M : ℝ
  R_pos : 0 < R
  lam_lt : ∀ ℓ, ‖lam ℓ‖ < R
  /-- The monomial coefficients `a_{j,κ}` of `eq:appNF-W`. -/
  ac : ℕ → (Fin d → ℕ) → ℂ
  /-- The monomial coefficients `b_{j,κ}` of `eq:appNF-B`. -/
  ab : ℕ → (Fin d → ℕ) → ℂ
  bound_ac : ∀ (j : ℕ) (κ : Fin d → ℕ), ‖ac j κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ)
  bound_ab : ∀ (j : ℕ) (κ : Fin d → ℕ), ‖ab j κ‖ ≤ M / R ^ (∑ ℓ, κ ℓ)
  /-- The coefficient-scale hypothesis, about the constructed orders. -/
  ge_c : ∀ j ≤ r, (r : ℝ) ≤ (j : ℝ) + paramOrder mu (ac j)
  /-- `ν♯` is a minimum, about the constructed orders. -/
  ge_b : ∀ j ≤ J, (nu : ℝ) ≤ (j : ℝ) + paramOrder mu (ab j)
  /-- Cauchy's estimate in the `x` variable, on a fixed smaller polydisc.  This is a bound in `j`
  and is not a consequence of the parameter expansion. -/
  Cb : ℝ
  R0 : ℝ
  Cb_nonneg : 0 ≤ Cb
  R0_pos : 0 < R0
  bound_b : ∀ (n j : ℕ), ‖scaledCoeff mu lam (ab j) n‖ ≤ Cb / R0 ^ j
  summable_b : ∀ (n : ℕ) (z : ℂ),
    Summable fun j : ℕ => scaledCoeff mu lam (ab j) n * (z / (n : ℂ)) ^ j

namespace MonomialStratum

variable {d : ℕ} (S : MonomialStratum d)

/-- **The bundle, built.**  `rho`, `sigma`, `gam`, `bet`, `ord_c` and `ord_b` are computed from the
monomial coefficients; only the two scale inequalities and the `x`-variable Cauchy data are carried
over from the input. -/
noncomputable def toAdaptedStratum : AdaptedStratum where
  r := S.r
  nu := S.nu
  J := S.J
  hJ := S.hJ
  c := fun n j => scaledCoeff S.mu S.lam (S.ac j) n
  b := fun n j => scaledCoeff S.mu S.lam (S.ab j) n
  rho := fun j => paramOrder S.mu (S.ac j)
  sigma := fun j => paramOrder S.mu (S.ab j)
  gam := fun j => levelSum (S.ac j) S.mu (paramOrder S.mu (S.ac j)) S.lam
  bet := fun j => levelSum (S.ab j) S.mu (paramOrder S.mu (S.ab j)) S.lam
  ord_c := fun j _ => hasOrder_scaledCoeff S.mu_pos S.R_pos (S.bound_ac j) S.lam_lt
  ge_c := S.ge_c
  ord_b := fun j _ => hasOrder_scaledCoeff S.mu_pos S.R_pos (S.bound_ab j) S.lam_lt
  ge_b := S.ge_b
  Cb := S.Cb
  R0 := S.R0
  Cb_nonneg := S.Cb_nonneg
  R0_pos := S.R0_pos
  bound_b := S.bound_b
  summable_b := S.summable_b

@[simp] theorem toAdaptedStratum_rho (j : ℕ) :
    S.toAdaptedStratum.rho j = paramOrder S.mu (S.ac j) := rfl

@[simp] theorem toAdaptedStratum_gam (j : ℕ) :
    S.toAdaptedStratum.gam j = levelSum (S.ac j) S.mu (paramOrder S.mu (S.ac j)) S.lam := rfl

@[simp] theorem toAdaptedStratum_sigma (j : ℕ) :
    S.toAdaptedStratum.sigma j = paramOrder S.mu (S.ab j) := rfl

@[simp] theorem toAdaptedStratum_bet (j : ℕ) :
    S.toAdaptedStratum.bet j = levelSum (S.ab j) S.mu (paramOrder S.mu (S.ab j)) S.lam := rfl

/-- The generic stratum of the denominator's `j`-th coefficient is open: this is the only sense in
which a *stratum* is constructed here, and it is where the leading function does not vanish. -/
theorem isOpen_generic (j : ℕ) :
    IsOpen {lam : Fin d → ℂ |
      levelSum (S.ac j) S.mu (paramOrder S.mu (S.ac j)) lam ≠ 0} :=
  isOpen_levelSum_ne_zero S.mu_pos _ _

end MonomialStratum

end NewtonBoundary
