/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.PickInfinite

/-!
# The Schoenberg--Edrei sum as a conclusion

Every statement in `PickInfinite` takes `∑ mᵢ/xᵢ + ∑ nⱼ/yⱼ < ∞` as a hypothesis.  The paper's
content is that it is a **conclusion**, and this module isolates the elementary half of that
implication: a bound on the truncated Edrei product at one positive point bounds the sum.

The mechanism is one inequality, `1 + ∑ αᵢ ≤ ∏(1 + αᵢ)` for nonnegative terms.  Bounded partial
products therefore give bounded partial sums, and a nonnegative series with bounded partial sums
converges.  There is no analysis in it at all.

What this does **not** do, and what remains of the direction, is produce the bound: that a totally
positive Toeplitz symbol is entire of exponential type with its zeros on the negative ray is the
Aissen--Schoenberg--Whitney--Edrei analysis, and nothing here attempts it.  The point of separating
the two is that the summability is then not an extra hypothesis about the *family* — it is a
consequence of a bound on the *symbol*, and the missing ingredient is a growth estimate rather than
anything about sums.

* `one_add_sum_le_prod_one_add` — the inequality.
* `summable_of_bounded_prod_one_add`, `summable_of_bounded_prod_one_add_mul` — summability from
  bounded partial products, at `1` and at any positive point.
* `summable_inv_of_bounded_prod` — the same in `PickInfinite`'s coordinates, where the atoms are
  `xᵢ = 1/αᵢ` and the sum is `∑ 1/xᵢ`.
* `not_summable_const_one` — the bound is load-bearing: without it the sum can diverge.

Sorry-free.
-/

open scoped BigOperators

namespace EdreiClass

/-- `1 + ∑ αᵢ ≤ ∏(1 + αᵢ)` for nonnegative terms.  The cross terms of the product are all
nonnegative, which is the whole of it. -/
theorem one_add_sum_le_prod_one_add {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) (n : ℕ) :
    1 + ∑ i ∈ Finset.range n, α i ≤ ∏ i ∈ Finset.range n, (1 + α i) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, Finset.prod_range_succ]
      have hsum : (0 : ℝ) ≤ ∑ i ∈ Finset.range n, α i :=
        Finset.sum_nonneg fun i _ => hα i
      have hone : (1 : ℝ) ≤ ∏ i ∈ Finset.range n, (1 + α i) := le_trans (by linarith) ih
      nlinarith [hα n, ih, hsum, hone]

/-- **Summability from bounded partial products.**  A nonnegative series whose `∏(1 + αᵢ)` partial
products are bounded converges. -/
theorem summable_of_bounded_prod_one_add {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) {C : ℝ}
    (hC : ∀ n, ∏ i ∈ Finset.range n, (1 + α i) ≤ C) : Summable α :=
  summable_of_sum_range_le hα fun n => by
    have h := one_add_sum_le_prod_one_add hα n
    have := hC n
    linarith

/-- The same at any positive point: the point scales out. -/
theorem summable_of_bounded_prod_one_add_mul {α : ℕ → ℝ} (hα : ∀ i, 0 ≤ α i) {x C : ℝ}
    (hx : 0 < x) (hC : ∀ n, ∏ i ∈ Finset.range n, (1 + α i * x) ≤ C) : Summable α := by
  have hscaled : Summable fun i => α i * x :=
    summable_of_bounded_prod_one_add (fun i => mul_nonneg (hα i) hx.le) hC
  refine (hscaled.mul_right x⁻¹).congr fun i => ?_
  field_simp

/-- **The Schoenberg--Edrei sum in `PickInfinite`'s coordinates.**  The atoms there are
`xᵢ = 1/αᵢ`, so the sum `∑ 1/xᵢ` that `summable_pickTerm` consumes is exactly what a bound on the
truncated Edrei numerator delivers. -/
theorem summable_inv_of_bounded_prod {x : ℕ → ℝ} (hx : ∀ i, 0 < x i) {C : ℝ}
    (hC : ∀ n, ∏ i ∈ Finset.range n, (1 + 1 / x i) ≤ C) :
    Summable fun i => 1 / x i :=
  summable_of_bounded_prod_one_add (fun i => div_nonneg zero_le_one (hx i).le) hC

/-- **The bound is load-bearing.**  Without it the sum can diverge: the constant family `αᵢ = 1`
has `∏(1 + αᵢ) = 2ⁿ`, unbounded, and `∑ αᵢ` divergent.  So the implication is not vacuous and the
growth estimate is doing work. -/
theorem not_summable_const_one : ¬ Summable fun _ : ℕ => (1 : ℝ) := by
  intro h
  have := h.tendsto_atTop_zero
  have h1 : ¬ Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) := by
    intro hcon
    have := tendsto_nhds_unique hcon tendsto_const_nhds
    norm_num at this
  exact h1 this

/-- And the unboundedness of its products, which is the hypothesis failing rather than the
conclusion being false by accident. -/
theorem prod_const_two_unbounded (C : ℝ) :
    ∃ n : ℕ, C < ∏ _i ∈ Finset.range n, (1 + (1 : ℝ)) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  rw [Finset.prod_const, Finset.card_range]
  norm_num
  exact hn

/-! ### Axiom footprint -/

/-- info: 'EdreiClass.one_add_sum_le_prod_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_add_sum_le_prod_one_add

/-- info: 'EdreiClass.summable_of_bounded_prod_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_of_bounded_prod_one_add

/-- info: 'EdreiClass.summable_inv_of_bounded_prod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms summable_inv_of_bounded_prod

end EdreiClass
