/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.FractionalCayley
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The Cayley germ is not `e^{γz}` times a rational function

`FractionalCayley.cayleySeries_not_rational` proves `D_a` is not rational for a noninteger `a`,
and says in its own docstring that this is weaker than what `prop:app-no-finite` invokes: a
Schoenberg--Edrei symbol need not be rational, so non-rationality alone does not place `D_a`
outside the spectral image.

This module closes the gap on the **finite-parameter stratum**.  A Schoenberg--Edrei symbol with
finitely many parameters is `e^{γz}∏(1+α_i z)/∏(1-β_j z)` -- exactly `e^{γz}` times a rational
function -- and `cayleySeries_not_isExpRational` rules that out at every noninteger `a`.  So the
whole finite-parameter stratum of the class is excluded, not just the rational one.

The argument is the same residue count, and the exponential is invisible to it.  Transporting the
ODE `(1-z²)D_a' = 2aD_a` through `Q·D_a = e^{γz}P` gives

  `(1-z²)(P'Q - PQ') = (2a - γ(1-z²))·PQ`,

which differs from `wronskian_ode` only by the term `γ(1-z²)`, and that term vanishes at the
singular point `z = 1` where the multiplicity count is taken.  Factoring `(X-1)^m` out of `P` and
`(X-1)^k` out of `Q` and evaluating there gives `a = k - m`, an integer.

What stays open is the **countable** stratum: a symbol with infinitely many parameters is not
`e^{γz}` times a rational function, and excluding it is the paper's non-meromorphy argument, which
needs the analytic germ -- a radius of convergence for `cayleySeries`, its continuation, and the
order of a meromorphic function at a pole.  Mathlib carries the last of these
(`Mathlib/Analysis/Meromorphic/Order.lean`) and this development carries none of the first two.

Sorry-free.
-/

namespace EdreiRecon

open PowerSeries

section NotExpRational

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- The chain rule for a rescaling. -/
theorem derivative_rescale (γ : K) (F : K⟦X⟧) :
    d⁄dX (rescale γ F) = C γ * rescale γ (d⁄dX F) := by
  ext n
  rw [coeff_derivative, coeff_rescale, PowerSeries.coeff_C_mul, coeff_rescale, coeff_derivative]
  ring

theorem derivative_rescale_exp (γ : K) :
    d⁄dX (rescale γ (exp K)) = C γ * rescale γ (exp K) := by
  rw [derivative_rescale, derivative_exp]

theorem rescale_exp_ne_zero (γ : K) : rescale γ (exp K) ≠ 0 := by
  intro h
  have h0 : constantCoeff (rescale γ (exp K)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
    simp
  rw [h] at h0
  simp at h0

/-- `F` is `e^{γz}` times a rational function: the shape of a Schoenberg--Edrei symbol with
finitely many parameters. -/
def IsExpRationalSeries (F : K⟦X⟧) : Prop :=
  ∃ (γ : K) (P Q : Polynomial K), Q ≠ 0 ∧
    (Q : K⟦X⟧) * F = rescale γ (exp K) * (P : K⟦X⟧)

theorem isExpRationalSeries_of_isRationalSeries {F : K⟦X⟧} (h : IsRationalSeries F) :
    IsExpRationalSeries F := by
  obtain ⟨P, Q, hQ, hPQ⟩ := h
  refine ⟨0, P, Q, hQ, ?_⟩
  rw [hPQ, rescale_zero_apply]
  simp

/-- **The Wronskian identity with the exponential factor.**  Only the extra term
`γ(1-z²)` distinguishes it from `wronskian_ode`, and that term vanishes at `z = 1`. -/
theorem wronskian_ode_exp (a γ : K) {P Q : Polynomial K}
    (hPQ : (Q : K⟦X⟧) * cayleySeries a = rescale γ (exp K) * (P : K⟦X⟧)) :
    (1 - Polynomial.X ^ 2) * (Polynomial.derivative P * Q - P * Polynomial.derivative Q)
      = (Polynomial.C (2 * a) - Polynomial.C γ * (1 - Polynomial.X ^ 2)) * (P * Q) := by
  set E : K⟦X⟧ := rescale γ (exp K) with hE
  have hEd : d⁄dX E = C γ * E := derivative_rescale_exp γ
  have hdiff : d⁄dX ((Q : K⟦X⟧) * cayleySeries a) = d⁄dX (E * (P : K⟦X⟧)) := by
    rw [hPQ]
  rw [Derivation.leibniz, Derivation.leibniz] at hdiff
  simp only [smul_eq_mul] at hdiff
  rw [hEd] at hdiff
  -- eliminate the series by multiplying through and canceling the unit `E`
  have key : E * ((P : K⟦X⟧) * ((1 - X ^ 2 : K⟦X⟧) * d⁄dX (Q : K⟦X⟧)
        + PowerSeries.C (2 * a) * (Q : K⟦X⟧)))
      = E * ((Q : K⟦X⟧) * ((1 - X ^ 2 : K⟦X⟧)
        * (PowerSeries.C γ * (P : K⟦X⟧) + d⁄dX (P : K⟦X⟧)))) := by
    linear_combination ((1 - X ^ 2 : K⟦X⟧) * (Q : K⟦X⟧)) * hdiff
      - ((Q : K⟦X⟧)) ^ 2 * cayleySeries_ode a
      - ((Q : K⟦X⟧) * PowerSeries.C (2 * a)
          + (1 - X ^ 2 : K⟦X⟧) * d⁄dX (Q : K⟦X⟧)) * hPQ
  have hcancel := mul_left_cancel₀ (rescale_exp_ne_zero (K := K) γ) key
  have hser : (1 - X ^ 2 : K⟦X⟧) *
      (d⁄dX (P : K⟦X⟧) * (Q : K⟦X⟧) - (P : K⟦X⟧) * d⁄dX (Q : K⟦X⟧))
      = (PowerSeries.C (2 * a) - PowerSeries.C γ * (1 - X ^ 2 : K⟦X⟧))
        * ((P : K⟦X⟧) * (Q : K⟦X⟧)) := by
    linear_combination -hcancel
  have hcoe : (((1 - Polynomial.X ^ 2) *
      (Polynomial.derivative P * Q - P * Polynomial.derivative Q) : Polynomial K) : K⟦X⟧)
      = ((((Polynomial.C (2 * a) - Polynomial.C γ * (1 - Polynomial.X ^ 2)) * (P * Q))
          : Polynomial K) : K⟦X⟧) := by
    push_cast [← PowerSeries.derivative_coe]
    exact hser
  exact Polynomial.coe_inj.mp hcoe

/-- **`D_a` is not `e^{γz}` times a rational function at a noninteger `a`.**  Every
Schoenberg--Edrei symbol with finitely many parameters has that shape, so the whole
finite-parameter stratum of the class is excluded. -/
theorem cayleySeries_not_isExpRational (a : K) (ha : ∀ n : ℤ, (n : K) ≠ a) :
    ¬ IsExpRationalSeries (cayleySeries a) := by
  rintro ⟨γ, P, Q, hQ, hPQ⟩
  have hser : cayleySeries a ≠ 0 := by
    intro h
    have h0 : coeff 0 (cayleySeries a) = 1 := by simp [cayleyCoeff]
    rw [h] at h0
    simp at h0
  have hP : P ≠ 0 := by
    intro h
    rw [h] at hPQ
    simp only [Polynomial.coe_zero, mul_zero] at hPQ
    rcases mul_eq_zero.mp hPQ with h1 | h2
    · exact hQ (Polynomial.coe_eq_zero_iff.mp h1)
    · exact hser h2
  have hw := wronskian_ode_exp a γ hPQ
  obtain ⟨m, P₁, hPfac, hP1⟩ :
      ∃ (m : ℕ) (P₁ : Polynomial K),
        (Polynomial.X - Polynomial.C (1 : K)) ^ m * P₁ = P ∧ Polynomial.eval 1 P₁ ≠ 0 :=
    ⟨P.rootMultiplicity 1, _, Polynomial.pow_mul_divByMonic_rootMultiplicity_eq P 1,
      Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hP⟩
  obtain ⟨k, Q₁, hQfac, hQ1⟩ :
      ∃ (k : ℕ) (Q₁ : Polynomial K),
        (Polynomial.X - Polynomial.C (1 : K)) ^ k * Q₁ = Q ∧ Polynomial.eval 1 Q₁ ≠ 0 :=
    ⟨Q.rootMultiplicity 1, _, Polynomial.pow_mul_divByMonic_rootMultiplicity_eq Q 1,
      Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero 1 hQ⟩
  subst hPfac
  subst hQfac
  have hshift := wronskian_shift (1 : K) m k P₁ Q₁
  have h1x : (1 - Polynomial.X ^ 2 : Polynomial K)
      = -(Polynomial.X + Polynomial.C (1 : K)) * (Polynomial.X - Polynomial.C (1 : K)) := by
    rw [Polynomial.C_1]; ring
  have hune : (Polynomial.X - Polynomial.C (1 : K)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  have key : (Polynomial.X - Polynomial.C (1 : K)) ^ (m + k) *
        (-(Polynomial.X + Polynomial.C (1 : K)) *
          ((Polynomial.C (m : K) - Polynomial.C (k : K)) * (P₁ * Q₁)
            + (Polynomial.X - Polynomial.C (1 : K)) *
              (Polynomial.derivative P₁ * Q₁ - P₁ * Polynomial.derivative Q₁)))
      = (Polynomial.X - Polynomial.C (1 : K)) ^ (m + k) *
          ((Polynomial.C (2 * a) - Polynomial.C γ * (1 - Polynomial.X ^ 2)) * (P₁ * Q₁)) := by
    linear_combination hw + (Polynomial.X + Polynomial.C (1 : K)) * hshift
      - (Polynomial.derivative ((Polynomial.X - Polynomial.C (1 : K)) ^ m * P₁)
            * ((Polynomial.X - Polynomial.C (1 : K)) ^ k * Q₁)
          - ((Polynomial.X - Polynomial.C (1 : K)) ^ m * P₁)
            * Polynomial.derivative ((Polynomial.X - Polynomial.C (1 : K)) ^ k * Q₁)) * h1x
  have key2 := mul_left_cancel₀ (pow_ne_zero (m + k) hune) key
  have heval := congrArg (Polynomial.eval (1 : K)) key2
  simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C, sub_self,
    zero_mul, add_zero, one_pow, sub_self] at heval
  have hne : Polynomial.eval 1 P₁ * Polynomial.eval 1 Q₁ ≠ 0 := mul_ne_zero hP1 hQ1
  have h2 : (-(2 : K) * ((m : K) - (k : K)) - 2 * a)
      * (Polynomial.eval 1 P₁ * Polynomial.eval 1 Q₁) = 0 := by linear_combination heval
  rcases mul_eq_zero.mp h2 with h | h
  · have hak : a = (k : K) - (m : K) := by linear_combination -h / 2
    exact ha ((k : ℤ) - (m : ℤ)) (by push_cast; exact hak.symm)
  · exact hne h

end NotExpRational

end EdreiRecon
