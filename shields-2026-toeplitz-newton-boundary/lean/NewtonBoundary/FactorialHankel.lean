import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Common
import Shields.LinearAlgebra.Matrix.FactorialHankel

/-!
# The factorial Hankel determinant

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, appendix A «Finite Newton-face
classification» (`app:Newton-proof`), `lem:appNF-effective-rank`, the factorial Hankel
determinant `eq:appNF-factorial-hankel`.

The coefficient of `c^{ϱ(e-ϱ)}` extracted from the exposed face carries the factor
`D_{ϱ,N} = det[1/(N-s-t)!]_{s,t=0}^{ϱ-1}`, taken with the convention `1/(-j)! = 0` for
`j > 0`.  Closed form and nonvanishing are what make that leading coefficient nonzero, so
that `C_{(k_i^0)}` is not identically zero and the profile survives the limit
`c = R e^{iψ}`, `R → ∞`.

The route is the paper's: `1/(N-s-t)! = (N-s)^{\underline t}/(N-s)!` turns the matrix into
a diagonal row scaling times the falling-factorial matrix, whose columns are the monic
`descPochhammer ℚ t` evaluated at the nodes `N-s`; that matrix has the Vandermonde
determinant of those nodes.

Sorry-free.
-/

namespace NewtonBoundary

export Shields (det_factHankel det_factHankel_ne_zero det_vandermonde_natCast
  det_vandermonde_sub_natCast factHankel factHankelEntry factHankelEntry_eq_descFactorial_div)

open Finset Matrix Polynomial
open scoped Nat

end NewtonBoundary
