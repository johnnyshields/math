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

**What is proved here are the cases `n = 1` and `n = 2`.**  They are the ones the
paper's own argument bottoms out on, and they already exhibit the mechanism: the
determinant is a *positive* multiple of `γ^{nk}`, so the sign is decided by `γ`
alone.  The general `n` needs the Vandermonde evaluation transported across the
factorial clearing — `Matrix.det_vandermonde` supplies the first half — and is
index bookkeeping rather than new mathematics; it is left unfinished rather than
stubbed, per `CLAUDE.md` § When a Lean `sorry` is admissible.

Sorry-free and axiom-clean.
-/
import Mathlib
import Shields.LinearAlgebra.Matrix.ExpVandermonde

open Finset Polynomial
open scoped Matrix

namespace EdreiClass

export Shields (det_descFactorial_matrix expCoeff_factor expVandermonde expVandermonde_one
  expVandermonde_two prod_gaps_eq_prod_factorial)

/-- The coefficients of `e^{γt}`: `a_m = γ^m/m!`. -/
noncomputable def expCoeff (γ : ℝ) (m : ℕ) : ℝ := γ ^ m / (Nat.factorial m : ℝ)

theorem expCoeff_pos {γ : ℝ} (hγ : 0 < γ) (k : ℕ) : 0 < expCoeff γ k := by
  rw [expCoeff]
  positivity

/-
[COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ExpVandermonde.lean, apart from
the namespace and import renaming.  Building block reused here; not new mathematics
of this paper.

Not identical to the source: `descPochhammer_monic_natDegree` is proved here and not
there, and `det_monic_eval_eq_pow` is proved by constructing the triangular coefficient
matrix directly, where the source calls
`Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde`.
-/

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

/-- **A monic family of degree `i` has the Vandermonde determinant.**  If `p i` is
monic of degree `i`, then `det[p_i(x_j)] = det[x_j^i]`: the coefficient matrix is
lower triangular with unit diagonal, so it contributes a factor `1`.

This is the "clearing factorials" step of `eq:exp-vandermonde` in general form. -/
theorem det_monic_eval_eq_pow {R : Type*} [CommRing R] {n : ℕ} (p : Fin n → R[X])
    (hmon : ∀ i, (p i).Monic) (hdeg : ∀ i : Fin n, (p i).natDegree = i) (x : Fin n → R) :
    (Matrix.of fun i j => (p i).eval (x j)).det
      = (Matrix.of fun i j : Fin n => (x j) ^ (i : ℕ)).det := by
  set C : Matrix (Fin n) (Fin n) R := Matrix.of fun i l => (p i).coeff l with hC
  have hCtri : ∀ i j : Fin n, i < j → C i j = 0 := fun i j hij =>
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact_mod_cast hij)
  have hCdiag : ∀ i : Fin n, C i i = 1 := by
    intro i
    have := (hmon i).coeff_natDegree
    rwa [hdeg] at this
  have hprod : (Matrix.of fun i j => (p i).eval (x j))
      = C * Matrix.of fun l j : Fin n => (x j) ^ (l : ℕ) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, hC]
    rw [Polynomial.eval_eq_sum_range' (n := n) (by rw [hdeg]; exact i.isLt),
      Fin.sum_univ_eq_sum_range (fun l => (p i).coeff l * x j ^ l) n]
  rw [hprod, Matrix.det_mul, Matrix.det_of_isLowerTriangular _ hCtri]
  simp [hCdiag]

/-- The descending-factorial polynomial `t(t-1)⋯(t-i+1)` is monic of degree `i`,
and evaluates at a natural number to the descending factorial.  This is the `P_i`
that clears `1/(k+j-i)!` against `1/(k+j)!`. -/
theorem descPochhammer_monic_natDegree (R : Type*) [CommRing R] [Nontrivial R]
    [NoZeroDivisors R] (i : ℕ) :
    (descPochhammer R i).Monic ∧ (descPochhammer R i).natDegree = i :=
  ⟨monic_descPochhammer R i, descPochhammer_natDegree R i⟩

end EdreiClass
