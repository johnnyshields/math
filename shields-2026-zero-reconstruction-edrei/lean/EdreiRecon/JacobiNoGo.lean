import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The Jacobi no-go

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §5.4
«Toeplitz--Hessenberg realization» (`subsec:functor-Hessenberg`), Proposition
`prop:Jacobi-no-go`: the staircase family `(Q_n)` is not in general the
characteristic-polynomial sequence of nested Jacobi sections, so the Sturm arrays are
not disguised orthogonal polynomials.

A no-go needs one witness, and the paper supplies it: for
`f(t) = (1-t)/((1+t)(1+2t))` the first four monic polynomials are

    Q₁ = 1,  Q₂ = p - 5/8,  Q₃ = p² - (5/4)p + 11/32,
    Q₄ = p³ - (15/8)p² + (69/64)p - 23/128,

indexed as in the paper, where `Q_n = B_n / (p d₁ⁿ)` is monic of degree `n - 1`.  The
first two Jacobi steps force `σ₁ = σ₂ = 5/8` and `ς₁² = 3/64`, and then

    Q₄ - (p - 5/8) Q₃ = -3(4p - 3)/256,

which is not a scalar multiple of `Q₂ = p - 5/8`.  The Jacobi entries are `σ` and `ς`
rather than `a` and `b` because the paper reserves `a_j` for the Laurent coefficients of
`1/ĥ` in `eq:hhat`.

Both halves are proved here.  `jacobi_residual` is the displayed residual, an identity in
`p`.  `jacobi_no_go` is the nonexistence of a three-term step at all: no pair `(σ, ς²)`
satisfies `Q₄ = (p - σ) Q₃ - ς² Q₂` identically.  Its proof needs only three
instantiations — `p = 5/8` (which kills `Q₂` and pins `σ = 3/4`), `p = 0`, `p = 1` —
already mutually inconsistent.

The Q's are declared here and re-derived from the Hessenberg sections of `1/ĥ` in
`EdreiRecon.Hessenberg`, whose `Q1_eq`--`Q4_eq` build `ĥ` from the symbol itself and
evaluate the sections against `Q2`, `Q3`, `Q4` below.  That module imports this one, so
the derivation cannot be stated here.  The same derivation runs in exact rational
arithmetic in `scripts/lean-pre/check_jacobi.py`, and `scripts/verify_jacobi_no_go.py`
reaches the polynomials by three independent routes.

Sorry-free.
-/

namespace EdreiRecon

/-- `Q₂` of `prop:Jacobi-no-go`, monic of degree one. -/
def Q2 (p : ℚ) : ℚ := p - 5 / 8

/-- `Q₃` of `prop:Jacobi-no-go`, monic of degree two. -/
def Q3 (p : ℚ) : ℚ := p ^ 2 - (5 / 4) * p + 11 / 32

/-- `Q₄` of `prop:Jacobi-no-go`, monic of degree three. -/
def Q4 (p : ℚ) : ℚ := p ^ 3 - (15 / 8) * p ^ 2 + (69 / 64) * p - 23 / 128

/-- The second Jacobi step: `Q₃ = (p - 5/8) Q₂ - 3/64`, so `σ₂ = 5/8` and
`ς₁² = 3/64` as the paper states. -/
theorem jacobi_step_two (p : ℚ) : Q3 p = (p - 5 / 8) * Q2 p - 3 / 64 := by
  simp only [Q2, Q3]; ring

/-- The residual the paper displays: after the `p²` coefficient forces `σ₃ = 5/8`,

    Q₄ - (p - 5/8) Q₃ = -3(4p - 3)/256. -/
theorem jacobi_residual (p : ℚ) :
    Q4 p - (p - 5 / 8) * Q3 p = -3 * (4 * p - 3) / 256 := by
  simp only [Q3, Q4]; ring

/-- The residual is not a scalar multiple of `Q₂`: no `ς²` gives
`-3(4p-3)/256 = -ς² (p - 5/8)`.  Comparing at `p = 5/8` forces `0 = -3/256 · (5/2 - 3)`,
i.e. `0 = 3/512`. -/
theorem jacobi_residual_not_multiple :
    ¬ ∃ ς2 : ℚ, ∀ p : ℚ, -3 * (4 * p - 3) / 256 = -ς2 * Q2 p := by
  rintro ⟨ς2, hς⟩
  have h := hς (5 / 8)
  norm_num [Q2] at h

/-- `prop:Jacobi-no-go`, the witness: there is no three-term Jacobi step for this
symbol.  No pair `(σ, ς²)` satisfies `Q₄ = (p - σ) Q₃ - ς² Q₂` identically in `p`.

Three instantiations suffice.  At `p = 5/8` the `Q₂` term drops out and `σ` is forced to
`3/4`; the `p²` coefficient of the same identity forces `σ = 5/8`; `p = 0` and `p = 1`
close the contradiction without needing the coefficient argument at all. -/
theorem jacobi_no_go : ¬ ∃ σ ς2 : ℚ, ∀ p : ℚ, Q4 p = (p - σ) * Q3 p - ς2 * Q2 p := by
  rintro ⟨σ, ς2, h⟩
  have h1 := h (5 / 8)
  have h2 := h 0
  have h3 := h 1
  norm_num [Q2, Q3, Q4] at h1 h2 h3
  linarith

end EdreiRecon
