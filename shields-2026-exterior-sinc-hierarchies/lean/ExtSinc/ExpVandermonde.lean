/-
# The exponential Toeplitz determinant

Formalizes `../shields-2026-exterior-sinc-hierarchies.tex`, §3 `lem:strict-pf`,
`eq:exp-vandermonde`: for the exponential symbol `e^{γt}`, whose coefficients are
`a_m = γ^m/m!`, the `n×n` Toeplitz minor starting at `k` evaluates in closed form,
\[
  \det[a_{k+j-i}]_{i,j=0}^{n-1}
    = \gamma^{nk}\frac{\prod_{j<n} j!}{\prod_{j<n} (k+j)!},
\]
a Vandermonde determinant at the nodes `k, k+1, …, k+n-1` once factorials are
cleared.  Positivity of the right-hand side at `γ > 0` is what gives the strict
inequality `eq:strict-rect` for the exponential factor of a Laguerre–Pólya
symbol.

`expVandermonde` proves this at **general `n`**, for `n ≤ k + 1`; the mechanism is
visible already in `expVandermonde_one` and `expVandermonde_two`, where the
determinant is a *positive* multiple of `γ^{nk}` so the sign is decided by `γ`
alone.  The general case factors each entry as a row factor `γ^{k-i}`, a column
factor `γ^j/(k+j)!`, and the descending factorial `(k+j)^{\underline{i}}`, whose
matrix is a monic-degree-`i` evaluation matrix and so has the Vandermonde
determinant.

Sorry-free and axiom-clean.
-/
import Mathlib
import Shields.LinearAlgebra.Matrix.ExpVandermonde

open Finset Polynomial
open scoped Matrix

namespace ExtSinc

export Shields (det_descFactorial_matrix det_monic_eval_eq_pow expCoeff expCoeff_factor
  expCoeff_pos expVandermonde expVandermonde_one expVandermonde_two prod_gaps_eq_prod_factorial)

/-! ### The Vandermonde value

`eq:exp-vandermonde` is a Vandermonde determinant at the consecutive nodes
`k, k+1, …, k+n-1` once factorials are cleared.  `Matrix.det_vandermonde`
evaluates it as `∏_{i<j}(v_j − v_i)`, which at consecutive integer nodes is
`∏_{i<j<n}(j − i)` — independent of `k`.  This module proves that product is the
superfactorial `∏_{j<n} j!`, which is the numerator of the closed form. -/

/-! ### The general case

Three steps, each now available:

* a monic family of degree `i` changes basis to the powers by a *unitriangular*
  matrix, so it has the same determinant (`det_monic_eval_eq_pow`);
* `(k+j-i)!` clears against `(k+j)!` through the descending factorial
  (`Nat.factorial_mul_descFactorial`), whose polynomial is `descPochhammer`,
  monic of degree `i`;
* `γ^{k+j-i} = γ^{k-i}·γ^j` factors out of rows and columns, contributing
  `γ^{nk}` in total (`Matrix.det_mul_row`, `Matrix.det_mul_column`). -/

end ExtSinc
