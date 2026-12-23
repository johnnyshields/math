import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Tactic.Common
import Shields.LinearAlgebra.Matrix.Hankel

/-!
# The moment functional and the vanishing of large Hankel determinants

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A
«Finite Newton-face classification» (`app:Newton-proof`), Lemma
`lem:appNF-effective-rank`, forward direction, together with the Hankel form
`eq:appNF-Jk-Hankel` it is read off.

The paper's argument.  Andréief's identity read backwards turns the profile
`eq:appNF-Jk` into the Hankel determinant

    J_k = det[ϖ_{s+t-2}]_{s,t=1}^{k},   ϖ_s = L(z^s),
    L(q) = (1/2πi) ∮_Γ q e^z H/P dz .

With `g = gcd(H,P)`, `P₁ = P/g` and `H₁ = H/g`, the integrand `q e^z H₁` is entire, so
`L(P₁ q) = 0` for every polynomial `q`: `L` annihilates the ideal `(P₁)` and factors
through `R[z]/(P₁)`, a module of rank `r_eff = deg P₁`.  Hence the moment matrix has rank
at most `r_eff` and every minor of size `k > r_eff` vanishes.

What is formalized here is that chain from `L(P₁ q) = 0` onward, in two steps:

* `recurrence_of_annihilates` — a functional killing every multiple of the monic
  `P₁ = X^d - Σ_{l<d} c_l X^l` has moments satisfying that linear recurrence.  This is
  the "factors through `R[z]/(P₁)`" step, in the form the determinant argument uses.
* `hankel_det_eq_zero` — a moment sequence obeying an order-`d` recurrence has every
  Hankel determinant of size `k > d` equal to zero.  The recurrence coefficients, with
  `1` in slot `d`, are an explicit null vector of the matrix.

`exists_hankel_det_ne_zero_at_order` shows the bound `k > d` is sharp, so neither statement is
vacuous.

**Scope.** What is *not* formalized is that `L` is the contour functional above and that
`q e^z H₁` being entire gives `L(P₁ q) = 0`; that step is complex analysis on `Γ` and is
taken as the hypothesis `hann`.  The passage `eq:appNF-Jk = eq:appNF-Jk-Hankel` **is** proved,
in `HankelForm.Jk_eq_hankel_det`; `scripts/verify_appA_andreief_confluent.py` checks it
numerically on confluent faces as well.

Sorry-free.
-/

namespace NewtonBoundary

export Shields (hankel hankel_det_eq_zero exists_hankel_det_ne_zero_at_order nullVec
  recurrence_of_annihilates sum_nullVec)

open Polynomial Matrix BigOperators

variable {R : Type*} [CommRing R]

end NewtonBoundary
