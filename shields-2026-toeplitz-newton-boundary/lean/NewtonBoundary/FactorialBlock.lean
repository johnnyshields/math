/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Blocks of `m` consecutive integers

The Taylor coefficients of `Φ_m` are `c_n = (m-1)!/((n+1)m-1)!`, so consecutive ones stand in the
ratio

\[
  \frac{c_{n-1}}{c_n} \;=\; \frac{((n+1)m-1)!}{(nm-1)!} \;=\; \prod_{i=0}^{m-1}(nm+i),
\]

a product of `m` consecutive integers.  Three facts about such a block are what the zero count
needs, and all three are elementary.

* `factorial_eq_mul_facBlock` — the block is the factorial ratio.
* `facBlock_gap` — consecutive blocks separate by at least `((n+2)/(n+1))^m`.  Termwise,
  `(n+1)((n+1)m+i) - (n+2)(nm+i) = m - i > 0`.
* `facBlock_sq_ge`, `facBlock_sq_le` — the block, squared, is the product of the symmetric pairs
  `x(S-x)` with `S = 2a+m-1`.  Each pair lies between its value at the ends of the block and its
  value at the middle, which puts the block between the geometric and the arithmetic mean of the
  endpoints.

The two-sided bound places `(r_kr_{k+1})^{1/2m}` near `(k+1)m`, midway between the two-term zeros
`s_k` and `s_{k+1}`, which is what lets the count be read against the Rouché discs.
-/

open Finset

namespace NewtonBoundary

/-- The product of the `m` consecutive integers starting at `a`. -/
def facBlock (a m : ℕ) : ℕ := ∏ i ∈ range m, (a + i)

@[simp] theorem facBlock_zero (a : ℕ) : facBlock a 0 = 1 := by simp [facBlock]

theorem facBlock_succ (a m : ℕ) : facBlock a (m + 1) = facBlock a m * (a + m) := by
  simp [facBlock, prod_range_succ]

/-- The block is the factorial ratio `(b+m)!/b!`. -/
theorem factorial_eq_mul_facBlock (b m : ℕ) :
    Nat.factorial (b + m) = Nat.factorial b * facBlock (b + 1) m := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hb : b + (m + 1) = (b + m) + 1 := by omega
      have hc : b + 1 + m = b + m + 1 := by omega
      rw [hb, Nat.factorial_succ, ih, facBlock_succ, hc]
      ring

/-- **The Hadamard gap between consecutive blocks.**  Termwise the difference is `m - i > 0`. -/
theorem facBlock_gap (n m : ℕ) :
    (n + 2) ^ m * facBlock (n * m) m ≤ (n + 1) ^ m * facBlock ((n + 1) * m) m := by
  have hL : (n + 2) ^ m * facBlock (n * m) m = ∏ i ∈ range m, ((n + 2) * (n * m + i)) := by
    simp only [facBlock, prod_mul_distrib, prod_const, card_range]
  have hR : (n + 1) ^ m * facBlock ((n + 1) * m) m
      = ∏ i ∈ range m, ((n + 1) * ((n + 1) * m + i)) := by
    simp only [facBlock, prod_mul_distrib, prod_const, card_range]
  rw [hL, hR]
  refine prod_le_prod fun i hi => ?_
  have hi' : i < m := mem_range.mp hi
  nlinarith [hi'.le]

/-- The block squared, as a product over the symmetric pairs about `S = 2a+m-1`. -/
theorem facBlock_sq (a m : ℕ) :
    facBlock a m ^ 2 = ∏ i ∈ range m, ((a + i) * (a + (m - 1 - i))) := by
  rw [prod_mul_distrib, sq]
  simp only [facBlock]
  congr 1
  exact (prod_range_reflect (fun i => a + i) m).symm

/-- **Below by the ends.**  Each symmetric pair `x(S-x)` is at least its value `a(a+m-1)` at the
ends of the block. -/
theorem facBlock_sq_ge (a m : ℕ) (hm : 1 ≤ m) :
    (a * (a + m - 1)) ^ m ≤ facBlock a m ^ 2 := by
  have hconst : (a * (a + m - 1)) ^ m = ∏ _i ∈ range m, (a * (a + m - 1)) := by
    rw [prod_const, card_range]
  rw [facBlock_sq, hconst]
  refine prod_le_prod fun i hi => ?_
  have hi' : i < m := mem_range.mp hi
  set j := m - 1 - i with hjdef
  have hij : i + j = m - 1 := by omega
  have ha : a + m - 1 = a + (i + j) := by omega
  rw [ha]
  nlinarith [Nat.zero_le (i * j)]

/-- **Above by the middle.**  Each symmetric pair satisfies `4x(S-x) ≤ S²`. -/
theorem facBlock_sq_le (a m : ℕ) (hm : 1 ≤ m) :
    4 ^ m * facBlock a m ^ 2 ≤ (2 * a + m - 1) ^ (2 * m) := by
  have hsq : (2 * a + m - 1) ^ (2 * m) = ∏ _i ∈ range m, ((2 * a + m - 1) ^ 2) := by
    rw [prod_const, card_range, ← pow_mul, mul_comm]
  have hL : 4 ^ m * facBlock a m ^ 2
      = ∏ i ∈ range m, (4 * ((a + i) * (a + (m - 1 - i)))) := by
    rw [prod_mul_distrib, prod_const, card_range, facBlock_sq]
  rw [hL, hsq]
  refine prod_le_prod fun i hi => ?_
  have hi' : i < m := mem_range.mp hi
  set j := m - 1 - i with hjdef
  have hS : 2 * a + m - 1 = (a + i) + (a + j) := by omega
  have key : ∀ x y : ℕ, 4 * (x * y) ≤ (x + y) ^ 2 := by
    intro x y
    zify
    nlinarith [sq_nonneg ((x : ℤ) - (y : ℤ))]
  rw [hS]
  exact key _ _

end NewtonBoundary
