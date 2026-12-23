import EdreiClass.Base.StaircaseFactor
import EdreiClass.ClusterDerivative

/-!
# `𝒟_{n,k}` is entire in the pencil parameter

Formalizes `shields-2026-edrei-spectral-classification.tex`, Appendix A
(`thm:app-cluster`) and §1 `eq:staircase-intro`.

`thm:app-cluster`'s proof defines `E_{n,k} = 𝒟_{n,k}/(𝒜_k ℜ_k^{-n}) - 1` and asserts that
*the numerator is entire in `z`*.  `ClusterDerivative` carries that as the hypothesis `hD`.
It is not an analytic fact at all: **the parameter enters the staircase minor polynomially**,
so the numerator is a polynomial and entirety is `Polynomial`'s own.

The reason is visible in the definitions and not in the contour representation.  The
Toeplitz entries are the coefficients of `pencilInv p d = (1 - p·h)^{-1}` with
`h = 1 - f` — `pencilDenom p d = 1 - p·h` is **affine in `p`** and the symbol coefficients
`d` do not involve `p` at all, `f = A/C` being the pencil-independent symbol of `eq:fAC`.
Expanding the geometric series, `[t^m](1 - p·h)^{-1} = ∑_{ℓ≤m} p^ℓ [t^m]h^ℓ` terminates
because `h` has zero constant term, so each entry is a polynomial in `p` and so is their
determinant.  `Base.StaircaseFactor.staircasePoly` is that determinant formed over `S[X]`,
and `staircasePoly_eval` evaluates it back.

Two things this does **not** silently assume.

* The approximants change `d` to `d^{(N)}` and leave it `p`-independent, so
  `𝒟^{(N)}_{n,k}` is a polynomial in `p` by the same argument, with no uniformity needed.
* The identification with the contour form of `AndreiefRep.det_staircase_eq_andreief` runs
  through its hypothesis `hB`, that the `B m` are the Taylor coefficients of
  `pencilSymbol p A C`.  `analyticAt_toeplitzMinor_of_coeff` states the transfer with that
  identification as an explicit hypothesis rather than assuming it.

`scripts/verify_lean_minor_holomorphy.py` checks that the minor really is a polynomial in the
parameter — degree, coefficient match against the geometric expansion, and agreement with the
Toeplitz determinant of the Taylor coefficients of `C/H_p` — at several ranks and orders.

Sorry-free.
-/

open scoped BigOperators
open Set Filter Topology

namespace EdreiClass.MinorHolomorphy

/-! ## The minor is a polynomial in the parameter -/

/-- **`𝒟_{n,k}` as a function of the pencil parameter is a polynomial evaluation.**  This is
`Base.StaircaseFactor.staircasePoly_eval` read as an equality of functions. -/
theorem staircaseMinor_eq_polyEval (d : ℕ → ℂ) (k n : ℕ) :
    (fun p : ℂ => staircaseMinor p d k n) = fun p : ℂ => (staircasePoly d k n).eval p :=
  funext fun p => (staircasePoly_eval d k n p).symm

/-- **The numerator of `thm:app-cluster` is entire.**  The parameter enters the staircase
minor polynomially, so no analysis is involved. -/
theorem differentiable_staircaseMinor (d : ℕ → ℂ) (k n : ℕ) :
    Differentiable ℂ fun p : ℂ => staircaseMinor p d k n := by
  rw [staircaseMinor_eq_polyEval]
  exact Polynomial.differentiable _

/-- The same, at a point: the `hD` hypothesis of
`ClusterDerivative.exists_const_cluster_final_and_derivative_of_analytic`. -/
theorem analyticAt_staircaseMinor (d : ℕ → ℂ) (k n : ℕ) (p : ℂ) :
    AnalyticAt ℂ (fun z : ℂ => staircaseMinor z d k n) p :=
  (differentiable_staircaseMinor d k n).analyticAt p

/-- The same, on a set. -/
theorem differentiableOn_staircaseMinor (d : ℕ → ℂ) (k n : ℕ) (Ω : Set ℂ) :
    DifferentiableOn ℂ (fun p : ℂ => staircaseMinor p d k n) Ω :=
  (differentiable_staircaseMinor d k n).differentiableOn

/-- The order-indexed family, in the shape `ClusterDerivative` consumes: for a fixed rank the
minor of every order is entire in the parameter. -/
theorem analyticAt_staircaseMinor_family (d : ℕ → ℂ) (k : ℕ) :
    ∀ n : ℕ, ∀ p : ℂ, AnalyticAt ℂ (fun z : ℂ => staircaseMinor z d k n) p :=
  fun n p => analyticAt_staircaseMinor d k n p

/-! ## Transfer to the contour representation

`AndreiefRep.det_staircase_eq_andreief` writes the minor of the Taylor coefficients `B` of
`pencilSymbol p A C` as the Andréief contour integral.  Those `B` depend on the parameter,
so entirety is not visible there; it becomes visible once they are identified with the
coefficients of `pencilInv p d`, which is exactly what makes `d` parameter-free. -/

/-- **The contour-form minor is entire, given the identification of its entries.**  The
hypothesis is that the Toeplitz entries at each parameter are the coefficients of
`pencilInv p d` for one parameter-free coefficient sequence `d` — which is what
`eq:fAC` supplies, `f = A/C` being independent of the pencil parameter. -/
theorem analyticAt_toeplitzMinor_of_coeff {k n : ℕ} {B : ℂ → ℕ → ℂ} {d : ℕ → ℂ}
    (hB : ∀ p : ℂ, ∀ m : ℕ, B p m = PowerSeries.coeff m (pencilInv p d)) (p₀ : ℂ) :
    AnalyticAt ℂ
      (fun p : ℂ => (Matrix.of fun i j : Fin k =>
        if n + (j : ℕ) < (i : ℕ) then 0 else B p (n + (j : ℕ) - (i : ℕ))).det) p₀ := by
  have hfun : (fun p : ℂ => (Matrix.of fun i j : Fin k =>
        if n + (j : ℕ) < (i : ℕ) then 0 else B p (n + (j : ℕ) - (i : ℕ))).det)
      = fun p : ℂ => staircaseMinor p d k n := by
    funext p
    rw [staircaseMinor]
    congr 1
    ext i j
    simp only [Matrix.of_apply, staircaseEntry]
    split_ifs with h
    · rfl
    · exact hB p _
  rw [hfun]
  exact analyticAt_staircaseMinor d k n p₀

/-! ## Axiom-footprint guards -/

/-- info: 'EdreiClass.MinorHolomorphy.differentiable_staircaseMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms differentiable_staircaseMinor

/-- info: 'EdreiClass.MinorHolomorphy.analyticAt_staircaseMinor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms analyticAt_staircaseMinor

/-- info: 'EdreiClass.MinorHolomorphy.analyticAt_toeplitzMinor_of_coeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms analyticAt_toeplitzMinor_of_coeff

end EdreiClass.MinorHolomorphy
