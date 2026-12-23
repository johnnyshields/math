/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsSignPath.lean (adjoint of the principal block: blk_projOp_antiT_adj for the source-end action)
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The sign-path equation

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`, `eq:sign-path`): for the changes `z_l = n_{i+1}(l) - n_i(l)` of the
indicators of a color at local start `l`, on every edge
`∑_l z_l² = (2 u_1 - 1) ∑_l z_l`.  "All nonzero changes have sign `2 u_1 - 1`."

`SignPath z s` is that equation with `s = 2 u_1 - 1 ∈ {1, -1}`.  For integer changes it forces every
change to lie in `{0, s}` (`sign_path_values`), since `z (z - s) ≥ 0` on integers with equality
exactly at `0` and `s`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Finset

/-- `eq:sign-path`: `∑ z_l² = s ∑ z_l`. -/
def SignPath {ι : Type*} (s : Finset ι) (z : ι → ℤ) (sgn : ℤ) : Prop :=
  ∑ l ∈ s, z l ^ 2 = sgn * ∑ l ∈ s, z l

theorem sign_path_values {ι : Type*} (s : Finset ι) (z : ι → ℤ) (sgn : ℤ) (hsgn : sgn = 1 ∨ sgn = -1)
    (h : SignPath s z sgn) : ∀ l ∈ s, z l = 0 ∨ z l = sgn := by
  have hnn : ∀ l ∈ s, 0 ≤ z l ^ 2 - sgn * z l := by
    intro l _
    rcases hsgn with rfl | rfl
    · rcases le_or_gt (z l) 0 with h1 | h1 <;> nlinarith
    · rcases le_or_gt (z l) (-1) with h1 | h1 <;> nlinarith
  have hsum : ∑ l ∈ s, (z l ^ 2 - sgn * z l) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_eq_zero.mpr h
  intro l hl
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum l hl
  have : z l * (z l - sgn) = 0 := by linear_combination h0
  rcases mul_eq_zero.mp this with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (by linarith)

end SkewRestorationClock.Operators
