/-
# The empirical Stieltjes transform as a logarithmic derivative

Formalizes the algebraic identity behind
`../shields-2026-exterior-sinc-hierarchies.tex`, §8 `sec:global`,
`eq:staircase-Stieltjes`: the Stieltjes transform of a measure supported on
finitely many atoms is the logarithmic derivative of the polynomial vanishing at
them,
\[
  \sum_j \frac1{z-\rho_j} = \frac{P'(z)}{P(z)},
  \qquad P(z)=\prod_j (z-\rho_j).
\]

The paper reads `G_{f,r} = -𝔯_k'/𝔯_k` in the limit and, at rank one
(`thm:scalar-exact`), `G_{f,1}(z) = -\frac{d}{dz}\log\chi(1/z)`.  What is proved
here is the statement that makes those limits statements *about* Stieltjes
transforms: for an arbitrary finite family of atoms, the empirical transform is
`logDeriv` of the polynomial vanishing at them.  The paper instantiates it at the
zeros of `D_{n,k}`, which `eq:staircase-Stieltjes` writes as
`D_{n,k}(z) = L_{n,k}z^k∏_j(z-ρ^{(k)}_{n,j})`; the lemmas below quantify over any
`ρ` and any index set, so `D_{n,k}` is one instance and not the hypothesis.

**The minus sign of `eq:staircase-Stieltjes` is not a factor orientation.**  Both
the paper and this module write the transform in the `(z-ρ)⁻¹` convention, so the
finite identity carries no sign; and reversing every factor to `(ρ_j-z)` would
not produce one either, since that multiplies the product by `(-1)^{|s|}` and a
constant factor leaves `logDeriv` unchanged.  The sign comes from the *exponent*
in `eq:exterior-determinant-asymptotic`, `D_{n,k} = 𝒜_k𝔯_k^{-n}(1+O(q_K^n))`:
`logDeriv D_{n,k} = logDeriv 𝒜_k - n·logDeriv 𝔯_k`, so dividing by `n` sends the
empirical transform to `-𝔯_k'/𝔯_k`.

Mathlib's `logDeriv f = deriv f / f` and `logDeriv_prod` do the work.  The step
this does *not* reach is Stieltjes **inversion** — recovering the limit measure
from its transform — which is what `thm:global-staircase` needs and Mathlib does
not carry; `MeasureTheory/Measure/ResolventTransform.lean` is the nearest thing
and is Banach-algebra flavored rather than the Stieltjes–Perron formula.

Sorry-free and axiom-clean.
-/
import Mathlib

open Finset

namespace ExtSinc

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **Paper §8 `eq:staircase-Stieltjes`, finite form.**  For finitely many atoms
`ρ_j`, none of them at `z`, the empirical Stieltjes transform `∑_j (z-ρ_j)⁻¹` is
the logarithmic derivative of `∏_j (z-ρ_j)` at `z`.

This is the identity that lets the paper pass between the transform of the zero
counting measure of `D_{n,k}` and the log-derivative of `D_{n,k}` itself. -/
theorem logDeriv_prod_sub (s : Finset ℕ) (ρ : ℕ → 𝕜) (z : 𝕜)
    (hz : ∀ j ∈ s, z - ρ j ≠ 0) :
    logDeriv (fun w => ∏ j ∈ s, (w - ρ j)) z = ∑ j ∈ s, (z - ρ j)⁻¹ := by
  rw [logDeriv_fun_prod (f := fun j w => w - ρ j) hz
    (fun j _ => (differentiable_id.sub_const (ρ j)).differentiableAt)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [logDeriv_apply]
  have : deriv (fun w : 𝕜 => w - ρ j) z = 1 := by
    simp
  rw [this, one_div]

/-- The same identity in the opposite atom convention: with the transform written
as `∑_j (ρ_j - z)⁻¹`, it is *minus* the log-derivative of `∏_j (w - ρ_j)`.

This is the sign bookkeeping of the convention alone.  `eq:staircase-Stieltjes`
is written in the `(z - ρ)⁻¹` convention that `logDeriv_prod_sub` matches, and
its minus has a different source — see the module header. -/
theorem neg_logDeriv_prod_sub (s : Finset ℕ) (ρ : ℕ → 𝕜) (z : 𝕜)
    (hz : ∀ j ∈ s, z - ρ j ≠ 0) :
    -logDeriv (fun w => ∏ j ∈ s, (w - ρ j)) z = ∑ j ∈ s, (ρ j - z)⁻¹ := by
  rw [logDeriv_prod_sub s ρ z hz, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show ρ j - z = -(z - ρ j) from by ring, inv_neg]

end ExtSinc
