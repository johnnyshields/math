/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.SchoenbergSumBound

/-!
# The Laguerre inequality at the origin, for a finite Pólya-frequency symbol

For a symbol `f(z) = \sum a_n z^n` the quantity `a_1^2 - 2 a_0 a_2` is the Laguerre expression
`f'(0)^2 - f(0) f''(0)` at the origin.  On the Edrei form
`e^{\gamma z}\prod(1+\alpha_j z)/\prod(1-\beta_j z)` it equals `\sum\alpha_j^2 - \sum\beta_j^2`,
so it is nonnegative exactly when the symbol carries no poles, and `\gamma` does not enter.

This file proves the nonnegativity in the case where the parameters are available with no analytic
input: a *finite* Pólya-frequency symbol is `\prod(1+\alpha_j z)` with every `\alpha_j > 0`
(`exists_prod_one_add_of_isFinitePFPoly`, which rests on the sector argument of `SchoenbergSector`
and on no representation theorem), and on such a product the Laguerre expression is the power sum
`\sum\alpha_j^2` exactly.

`laguerre_eq_sum_sq_prod_one_add` is that identity, proved by induction on the multiset of
parameters: adjoining a factor `1 + \alpha z` shifts the linear coefficient by `\alpha` and the
quadratic coefficient by `\alpha` times the linear one, and the two shifts cancel, leaving
`\alpha^2`.  It holds over any commutative ring, with no positivity and no reality.

The infinite case does not follow from this by truncation: a truncation of a Pólya-frequency
sequence need not be a Pólya-frequency sequence, so a general symbol needs its approximating
polynomials to be Pólya-frequency themselves, which is a separate statement.

## Main results

* `EdreiClass.laguerre_eq_sum_sq_prod_one_add` -- the Laguerre expression is the power sum
* `EdreiClass.laguerre_nonneg_of_isFinitePFPoly` -- `a_1^2 \ge 2 a_0 a_2` for a finite symbol

## Tags

Laguerre inequality, Polya frequency, Newton inequality, power sum
-/

open Polynomial

namespace EdreiClass

/-! ### The Laguerre expression on a product of linear factors -/

/-- **The Laguerre expression on a finite product of linear factors is a power sum.**
For `P = \prod(1 + r_i X)`,

`P_1^2 - 2 P_0 P_2 = \sum r_i^2`,

where `P_k` is the coefficient of `X^k`.  The `r_i` need be neither real nor positive; this is an
identity of coefficients over any commutative ring. -/
theorem laguerre_eq_sum_sq_prod_one_add {R : Type*} [CommRing R] (rs : Multiset R) :
    ((rs.map fun r => 1 + C r * X).prod).coeff 1 ^ 2
        - 2 * ((rs.map fun r => 1 + C r * X).prod).coeff 0
            * ((rs.map fun r => 1 + C r * X).prod).coeff 2
      = (rs.map fun r => r ^ 2).sum := by
  induction rs using Multiset.induction with
  | empty => simp [Polynomial.coeff_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    set Q := (s.map fun r => 1 + C r * X).prod with hQ
    have hQ0 : Q.coeff 0 = 1 := coeff_zero_prod_one_add s
    have hshift : ∀ n : ℕ, (C a * X * Q).coeff (n + 1) = a * Q.coeff n := by
      intro n
      rw [mul_assoc, coeff_C_mul, coeff_X_mul]
    have h0 : ((1 + C a * X) * Q).coeff 0 = 1 := by
      rw [add_mul, one_mul, coeff_add, hQ0, mul_assoc, coeff_C_mul]
      simp
    have h1 : ((1 + C a * X) * Q).coeff 1 = Q.coeff 1 + a * Q.coeff 0 := by
      rw [add_mul, one_mul, coeff_add, hshift 0]
    have h2 : ((1 + C a * X) * Q).coeff 2 = Q.coeff 2 + a * Q.coeff 1 := by
      rw [add_mul, one_mul, coeff_add, show (2 : ℕ) = 1 + 1 from rfl, hshift 1]
    rw [h0, h1, h2, hQ0]
    rw [hQ0] at ih
    linear_combination ih

/-! ### The inequality for a finite Pólya-frequency symbol -/

/-- **The Laguerre inequality at the origin, for a finite Pólya-frequency symbol.**
`a_1^2 \ge 2 a_0 a_2`, with slack exactly the sum of the squares of the Edrei parameters.

The hypothesis is total positivity of the coefficient sequence and nothing else.  The proof runs
through the finite Edrei form, which is itself a consequence of the sector argument -- so the
inequality is obtained here without assuming any representation of the symbol. -/
theorem laguerre_nonneg_of_isFinitePFPoly {P : Polynomial ℝ} (hP : IsFinitePFPoly P) :
    2 * P.coeff 0 * P.coeff 2 ≤ P.coeff 1 ^ 2 := by
  obtain ⟨a, hpos, _, hfac⟩ := exists_prod_one_add_of_isFinitePFPoly hP
  have hid : P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2 = (a.map fun r => r ^ 2).sum := by
    conv_lhs => rw [hfac]
    exact laguerre_eq_sum_sq_prod_one_add a
  have hnn : 0 ≤ (a.map fun r => r ^ 2).sum := by
    refine Multiset.sum_nonneg fun x hx => ?_
    obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hx
    positivity
  linarith [hid ▸ hnn]

/-- The slack in the Laguerre inequality is the power sum of the Edrei parameters, exactly. -/
theorem laguerre_slack_of_isFinitePFPoly {P : Polynomial ℝ} (hP : IsFinitePFPoly P) :
    ∃ a : Multiset ℝ, (∀ t ∈ a, 0 < t) ∧ Multiset.card a = P.natDegree ∧
      P.coeff 1 ^ 2 - 2 * P.coeff 0 * P.coeff 2 = (a.map fun r => r ^ 2).sum := by
  obtain ⟨a, hpos, hcard, hfac⟩ := exists_prod_one_add_of_isFinitePFPoly hP
  refine ⟨a, hpos, hcard, ?_⟩
  conv_lhs => rw [hfac]
  exact laguerre_eq_sum_sq_prod_one_add a

/-! ### Axiom guards -/

section AxiomCheck

/-- info: 'EdreiClass.laguerre_eq_sum_sq_prod_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms laguerre_eq_sum_sq_prod_one_add

/-- info: 'EdreiClass.laguerre_nonneg_of_isFinitePFPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms laguerre_nonneg_of_isFinitePFPoly

/-- info: 'EdreiClass.laguerre_slack_of_isFinitePFPoly' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms laguerre_slack_of_isFinitePFPoly

end AxiomCheck

end EdreiClass
