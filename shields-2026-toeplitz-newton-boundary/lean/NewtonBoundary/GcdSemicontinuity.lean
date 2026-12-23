/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import Shields.Analysis.Polynomial.GcdSemicontinuity

/-!
# Upper semicontinuity of `\deg\gcd`, and what "generically" costs

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A (`app:Newton-proof`), the
step of the converse of `lem:appNF-effective-rank` that selects the parameter:

> fix `λ^0` in the dense open subset of `Σ` on which the generic value is attained;
> `\deg\gcd` is upper semicontinuous, so that subset is the complement of an analytic set.

The semicontinuity is **algebraic**, not analytic geometry: the Bézout comparison turns "common
factor of degree `≥ d`" into a nonzero syzygy in a fixed finite-dimensional space, and a
projection along a compact factor is closed.  No analyticity of the family is used anywhere;
continuity of the coefficients is enough.

That closes the paper's step twice over.  The set `\{r_{\mathrm{eff}} ≥ k\}` is open, so it is
either empty or meets every dense set: a property holding *generically* on the stratum in fact
holds at **every** point of it, and conversely a single point where `r_{\mathrm{eff}} ≥ k` is
all the converse of `lem:appNF-effective-rank` ever needs.  The paper's
"dense open subset on which the generic value is attained" is therefore not required.

The mathematics is paper-independent and lives in `Shields.Analysis.Polynomial.GcdSemicontinuity`;
this module re-exports it under the paper's namespace.

Sorry-free.
-/

namespace NewtonBoundary

export Shields (HasCommonFactor hasCommonFactor_zero exists_bezout hasCommonFactor_iff toPoly
  coeff_toPoly toPoly_eq_zero_iff natDegree_toPoly_le toPoly_coeff toPoly_smul coeff_toPoly_mul
  isClosed_hasCommonFactor isOpen_not_hasCommonFactor)

end NewtonBoundary
