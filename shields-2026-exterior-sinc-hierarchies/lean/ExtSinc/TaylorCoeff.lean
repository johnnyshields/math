/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Mathlib
import Shields.Analysis.Calculus.TaylorCoeff

/-!
# Taylor coefficients, and the formal inverse they compute

§6 `thm:exterior-cluster` of `../shields-2026-exterior-sinc-hierarchies.tex` is proved on the
**contour** coefficients of the pencil resolvent, while §1 `eq:staircase-intro` defines the
staircase minor from the **formal** ones — the coefficients of the power series
`F_p = (1 - p\,h)^{-1}` inverted in `PowerSeries`.  `ClusterResidue` therefore states its results
for an abstract `B : ℤ → ℂ` satisfying `B m = (2πi)^{-1}∮ G(z)z^{-m-1}dz`, and nothing so far
identified that `B` with the paper's `B_m(p)`.

This module supplies the identification, in two steps that meet at the Taylor coefficient
`taylorCoeff F m = (m!)^{-1}F^{(m)}(0)`:

* **Contour to Taylor** — `taylorCoeff_eq_circleIntegral` is Cauchy's formula for derivatives, and
  `circleIntegral_mul_zpow_eq_zero_of_neg` is Cauchy's theorem, which is the paper's convention
  `B_m = 0` for `m < 0`.
* **Taylor to formal** — `taylorCoeff_eq_coeff_of_mul_eq_one`.  A power series with unit constant
  term has a unique inverse because the coefficient equations are triangular with unit diagonal,
  and *any* sequence satisfying them is that inverse.  The Taylor coefficients satisfy them by
  the Leibniz rule, so an analytic reciprocal has the formal reciprocal's coefficients.

No convergence estimate enters.  The identification is not "the formal series converges to the
analytic function" — which would need a majorant — but the weaker and purely algebraic statement
that both coefficient sequences solve the same triangular system.

## Main results

* `taylorCoeff_mul` — the Cauchy product, from `iteratedDeriv_mul`.
* `taylorCoeff_eq_coeff_of_mul_eq_one` — **the formal inverse is computed by the analytic one**.
* `taylorCoeff_eq_circleIntegral`, `circleIntegral_mul_zpow_eq_zero_of_neg` — the contour side.

Sorry-free.
-/

open scoped Real
open Complex Filter Metric Nat Set Topology

namespace ExtSinc

export Shields (circleIntegral_mul_zpow_eq_zero_of_neg taylorCoeff taylorCoeff_congr
  taylorCoeff_eq_circleIntegral taylorCoeff_eq_coeff_of_mul_eq_one taylorCoeff_mul taylorCoeff_one
  taylorCoeff_one_sub_const_mul taylorCoeff_zero)

/-! ### The Taylor coefficient -/

/-! ### The formal inverse is computed by the analytic one -/

/-! ### The contour side -/

/-! ### Axiom footprint -/

/--
info: 'Shields.taylorCoeff_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms Shields.taylorCoeff_mul

/--
info: 'Shields.taylorCoeff_eq_coeff_of_mul_eq_one' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.taylorCoeff_eq_coeff_of_mul_eq_one

/--
info: 'Shields.taylorCoeff_eq_circleIntegral' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.taylorCoeff_eq_circleIntegral

/--
info: 'Shields.circleIntegral_mul_zpow_eq_zero_of_neg' depends on axioms: [propext,
Classical.choice,
Quot.sound]
-/
#guard_msgs in
#print axioms Shields.circleIntegral_mul_zpow_eq_zero_of_neg

end ExtSinc
