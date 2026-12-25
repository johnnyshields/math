/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CenterWitness.Inputs

/-!
# The inputs of `om.E` and of its turn, solved, with their derivatives

The values of the two inputs and of their derivatives, solved from the triangular tests.
-/

namespace SkewExistenceAyb.CenterWitness

open SkewGluing Finset
open PowerSeries (coeff)

theorem b_eleven : b 11 = 0 := by
  refine (isInput_uA connB).support _ ?_
  rw [om_rotate_compose_cell]
  decide +kernel

theorem a_three : a 3 = 0 := a_supp.1
theorem a_nine : a 9 = 0 := a_supp.2
theorem b_five : b 5 = 0 := b_supp

theorem a1_eq : a 1 = -(hK 1) := by
  have e := ta 1 (by decide)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero]
    at e
  linear_combination e

theorem a2_eq : a 2 = -(hK 3 + hK 2 * a 1) / hK 1 := by
  have e := ta 3 (by decide)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      a_three] at e
  rw [eq_div_iff hK_one_ne]
  linear_combination e

theorem a4_eq : a 4 = -(hK 4 + hK 3 * a 1 + hK 2 * a 2) := by
  have e := ta 4 (by decide)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      a_three] at e
  linear_combination e

theorem a5_eq : a 5 = -(hK 5 + hK 4 * a 1 + hK 3 * a 2 + hK 1 * a 4) := by
  have e := ta 5 (by decide)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      a_three] at e
  linear_combination e

theorem b1_eq : b 1 = -(hK 1) := by
  have e := tb 1 (by decide)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero]
    at e
  linear_combination e

theorem b2_eq : b 2 = -(hK 2 + hK 1 * b 1) := by
  have e := tb 2 (by decide)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero]
    at e
  linear_combination e

theorem b3_eq : b 3 = -(hK 3 + hK 2 * b 1 + hK 1 * b 2) := by
  have e := tb 3 (by decide)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero]
    at e
  linear_combination e

theorem b4_eq : b 4 = -(hK 5 + hK 4 * b 1 + hK 3 * b 2 + hK 2 * b 3) / hK 1 := by
  have e := tb 5 (by decide)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      b_five] at e
  rw [eq_div_iff hK_one_ne]
  linear_combination e

theorem da1 (ℓ : ℕ+) : dh ℓ (a 1)
    = -(if (ℓ : ℕ) ≤ 1 then a (1 - ℓ) else 0) := by
  have e := heat_dh (ta 1 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      dh_one] at e
  linear_combination e

theorem da2 (ℓ : ℕ+) : dh ℓ (a 2)
    = (-(if (ℓ : ℕ) ≤ 3 then a (3 - ℓ) else 0) - hK 2 * dh ℓ (a 1)) / hK 1 := by
  have e := heat_dh (ta 3 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      dh_one, a_three, dh_zero] at e
  rw [eq_div_iff hK_one_ne]
  linear_combination e

theorem da4 (ℓ : ℕ+) : dh ℓ (a 4)
    = -(if (ℓ : ℕ) ≤ 4 then a (4 - ℓ) else 0) - hK 3 * dh ℓ (a 1) - hK 2 * dh ℓ (a 2) := by
  have e := heat_dh (ta 4 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      dh_one, a_three, dh_zero] at e
  linear_combination e

theorem da5 (ℓ : ℕ+) : dh ℓ (a 5)
    = -(if (ℓ : ℕ) ≤ 5 then a (5 - ℓ) else 0) - hK 4 * dh ℓ (a 1) - hK 3 * dh ℓ (a 2) - hK 1 * dh ℓ
        (a 4) := by
  have e := heat_dh (ta 5 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      dh_one, a_three, dh_zero] at e
  linear_combination e

theorem da6 (ℓ : ℕ+) : dh ℓ (a 6)
    = -(if (ℓ : ℕ) ≤ 6 then a (6 - ℓ) else 0) - hK 5 * dh ℓ (a 1) - hK 4 * dh ℓ (a 2) - hK 2 * dh ℓ
        (a 4) - hK 1 * dh ℓ (a 5) := by
  have e := heat_dh (ta 6 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      dh_one, a_three, dh_zero] at e
  linear_combination e

theorem da7 (ℓ : ℕ+) : dh ℓ (a 7)
    = -(if (ℓ : ℕ) ≤ 7 then a (7 - ℓ) else 0) - hK 6 * dh ℓ (a 1) - hK 5 * dh ℓ (a 2) - hK 3 * dh ℓ
        (a 4) - hK 2 * dh ℓ (a 5) - hK 1 * dh ℓ (a 6) := by
  have e := heat_dh (ta 7 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      dh_one, a_three, dh_zero] at e
  linear_combination e

theorem da8 (ℓ : ℕ+) : dh ℓ (a 8)
    = (-(if (ℓ : ℕ) ≤ 9 then a (9 - ℓ) else 0) - hK 8 * dh ℓ (a 1) - hK 7 * dh ℓ (a 2) - hK 5 * dh
        ℓ (a 4) - hK 4 * dh ℓ (a 5) - hK 3 * dh ℓ (a 6) - hK 2 * dh ℓ (a 7)) / hK 1 := by
  have e := heat_dh (ta 9 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      dh_one, a_three, a_nine, dh_zero] at e
  rw [eq_div_iff hK_one_ne]
  linear_combination e

theorem da10 (ℓ : ℕ+) : dh ℓ (a 10)
    = -(if (ℓ : ℕ) ≤ 10 then a (10 - ℓ) else 0) - hK 9 * dh ℓ (a 1) - hK 8 * dh ℓ (a 2) - hK 6 * dh
        ℓ (a 4) - hK 5 * dh ℓ (a 5) - hK 4 * dh ℓ (a 6) - hK 3 * dh ℓ (a 7) - hK 2 * dh ℓ (a 8) :=
        by
  have e := heat_dh (ta 10 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      dh_one, a_three, a_nine, dh_zero] at e
  linear_combination e

theorem da3 (ℓ : ℕ+) : dh ℓ (a 3) = 0 := by rw [a_three, dh_zero]

theorem da9 (ℓ : ℕ+) : dh ℓ (a 9) = 0 := by rw [a_nine, dh_zero]

theorem db1 (ℓ : ℕ+) : dh ℓ (b 1)
    = -(if (ℓ : ℕ) ≤ 1 then b (1 - ℓ) else 0) := by
  have e := heat_dh (tb 1 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      dh_one] at e
  linear_combination e

theorem db2 (ℓ : ℕ+) : dh ℓ (b 2)
    = -(if (ℓ : ℕ) ≤ 2 then b (2 - ℓ) else 0) - hK 1 * dh ℓ (b 1) := by
  have e := heat_dh (tb 2 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      dh_one] at e
  linear_combination e

theorem db3 (ℓ : ℕ+) : dh ℓ (b 3)
    = -(if (ℓ : ℕ) ≤ 3 then b (3 - ℓ) else 0) - hK 2 * dh ℓ (b 1) - hK 1 * dh ℓ (b 2) := by
  have e := heat_dh (tb 3 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      dh_one] at e
  linear_combination e

theorem db4 (ℓ : ℕ+) : dh ℓ (b 4)
    = (-(if (ℓ : ℕ) ≤ 5 then b (5 - ℓ) else 0) - hK 4 * dh ℓ (b 1) - hK 3 * dh ℓ (b 2) - hK 2 * dh
        ℓ (b 3)) / hK 1 := by
  have e := heat_dh (tb 5 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      dh_one, b_five, dh_zero] at e
  rw [eq_div_iff hK_one_ne]
  linear_combination e

theorem db6 (ℓ : ℕ+) : dh ℓ (b 6)
    = -(if (ℓ : ℕ) ≤ 6 then b (6 - ℓ) else 0) - hK 5 * dh ℓ (b 1) - hK 4 * dh ℓ (b 2) - hK 3 * dh ℓ
        (b 3) - hK 2 * dh ℓ (b 4) := by
  have e := heat_dh (tb 6 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      dh_one, b_five, dh_zero] at e
  linear_combination e

theorem db7 (ℓ : ℕ+) : dh ℓ (b 7)
    = -(if (ℓ : ℕ) ≤ 7 then b (7 - ℓ) else 0) - hK 6 * dh ℓ (b 1) - hK 5 * dh ℓ (b 2) - hK 4 * dh ℓ
        (b 3) - hK 3 * dh ℓ (b 4) - hK 1 * dh ℓ (b 6) := by
  have e := heat_dh (tb 7 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      dh_one, b_five, dh_zero] at e
  linear_combination e

theorem db8 (ℓ : ℕ+) : dh ℓ (b 8)
    = -(if (ℓ : ℕ) ≤ 8 then b (8 - ℓ) else 0) - hK 7 * dh ℓ (b 1) - hK 6 * dh ℓ (b 2) - hK 5 * dh ℓ
        (b 3) - hK 4 * dh ℓ (b 4) - hK 2 * dh ℓ (b 6) - hK 1 * dh ℓ (b 7) := by
  have e := heat_dh (tb 8 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      dh_one, b_five, dh_zero] at e
  linear_combination e

theorem db9 (ℓ : ℕ+) : dh ℓ (b 9)
    = -(if (ℓ : ℕ) ≤ 9 then b (9 - ℓ) else 0) - hK 8 * dh ℓ (b 1) - hK 7 * dh ℓ (b 2) - hK 6 * dh ℓ
        (b 3) - hK 5 * dh ℓ (b 4) - hK 3 * dh ℓ (b 6) - hK 2 * dh ℓ (b 7) - hK 1 * dh ℓ (b 8) := by
  have e := heat_dh (tb 9 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      dh_one, b_five, dh_zero] at e
  linear_combination e

theorem db10 (ℓ : ℕ+) : dh ℓ (b 10)
    = (-(if (ℓ : ℕ) ≤ 11 then b (11 - ℓ) else 0) - hK 10 * dh ℓ (b 1) - hK 9 * dh ℓ (b 2) - hK 8 *
        dh ℓ (b 3) - hK 7 * dh ℓ (b 4) - hK 5 * dh ℓ (b 6) - hK 4 * dh ℓ (b 7) - hK 3 * dh ℓ (b 8)
        - hK 2 * dh ℓ (b 9)) / hK 1 := by
  have e := heat_dh (tb 11 (by decide)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      dh_one, b_five, b_eleven, dh_zero] at e
  rw [eq_div_iff hK_one_ne]
  linear_combination e

theorem db5 (ℓ : ℕ+) : dh ℓ (b 5) = 0 := by rw [b_five, dh_zero]

theorem db11 (ℓ : ℕ+) : dh ℓ (b 11) = 0 := by rw [b_eleven, dh_zero]

theorem qa1 (ℓ : ℕ+) : qa ℓ 1 = dh ℓ (a 1) := by
  have h := q_rec connA ℓ 1
  change dh ℓ (a 1) = ∑ k ∈ range (1 + 1), qa ℓ k * a (1 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa2 (ℓ : ℕ+) : qa ℓ 2 = dh ℓ (a 2) - qa ℓ 1 * a 1 := by
  have h := q_rec connA ℓ 2
  change dh ℓ (a 2) = ∑ k ∈ range (2 + 1), qa ℓ k * a (2 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa3 (ℓ : ℕ+) : qa ℓ 3 = dh ℓ (a 3) - qa ℓ 1 * a 2 - qa ℓ 2 * a 1 := by
  have h := q_rec connA ℓ 3
  change dh ℓ (a 3) = ∑ k ∈ range (3 + 1), qa ℓ k * a (3 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa4 (ℓ : ℕ+) : qa ℓ 4 = dh ℓ (a 4) - qa ℓ 1 * a 3 - qa ℓ 2 * a 2 - qa ℓ 3 * a 1 := by
  have h := q_rec connA ℓ 4
  change dh ℓ (a 4) = ∑ k ∈ range (4 + 1), qa ℓ k * a (4 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa5 (ℓ : ℕ+) : qa ℓ 5 = dh ℓ (a 5) - qa ℓ 1 * a 4 - qa ℓ 2 * a 3 - qa ℓ 3 * a 2 - qa ℓ 4 *
    a 1 := by
  have h := q_rec connA ℓ 5
  change dh ℓ (a 5) = ∑ k ∈ range (5 + 1), qa ℓ k * a (5 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa6 (ℓ : ℕ+) : qa ℓ 6 = dh ℓ (a 6) - qa ℓ 1 * a 5 - qa ℓ 2 * a 4 - qa ℓ 3 * a 3 - qa ℓ 4 *
    a 2 - qa ℓ 5 * a 1 := by
  have h := q_rec connA ℓ 6
  change dh ℓ (a 6) = ∑ k ∈ range (6 + 1), qa ℓ k * a (6 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa7 (ℓ : ℕ+) : qa ℓ 7 = dh ℓ (a 7) - qa ℓ 1 * a 6 - qa ℓ 2 * a 5 - qa ℓ 3 * a 4 - qa ℓ 4 *
    a 3 - qa ℓ 5 * a 2 - qa ℓ 6 * a 1 := by
  have h := q_rec connA ℓ 7
  change dh ℓ (a 7) = ∑ k ∈ range (7 + 1), qa ℓ k * a (7 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa8 (ℓ : ℕ+) : qa ℓ 8 = dh ℓ (a 8) - qa ℓ 1 * a 7 - qa ℓ 2 * a 6 - qa ℓ 3 * a 5 - qa ℓ 4 *
    a 4 - qa ℓ 5 * a 3 - qa ℓ 6 * a 2 - qa ℓ 7 * a 1 := by
  have h := q_rec connA ℓ 8
  change dh ℓ (a 8) = ∑ k ∈ range (8 + 1), qa ℓ k * a (8 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa9 (ℓ : ℕ+) : qa ℓ 9 = dh ℓ (a 9) - qa ℓ 1 * a 8 - qa ℓ 2 * a 7 - qa ℓ 3 * a 6 - qa ℓ 4 *
    a 5 - qa ℓ 5 * a 4 - qa ℓ 6 * a 3 - qa ℓ 7 * a 2 - qa ℓ 8 * a 1 := by
  have h := q_rec connA ℓ 9
  change dh ℓ (a 9) = ∑ k ∈ range (9 + 1), qa ℓ k * a (9 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa10 (ℓ : ℕ+) : qa ℓ 10 = dh ℓ (a 10) - qa ℓ 1 * a 9 - qa ℓ 2 * a 8 - qa ℓ 3 * a 7 - qa ℓ 4
    * a 6 - qa ℓ 5 * a 5 - qa ℓ 6 * a 4 - qa ℓ 7 * a 3 - qa ℓ 8 * a 2 - qa ℓ 9 * a 1 := by
  have h := q_rec connA ℓ 10
  change dh ℓ (a 10) = ∑ k ∈ range (10 + 1), qa ℓ k * a (10 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qb1 (ℓ : ℕ+) : qb ℓ 1 = dh ℓ (b 1) := by
  have h := q_rec connB ℓ 1
  change dh ℓ (b 1) = ∑ k ∈ range (1 + 1), qb ℓ k * b (1 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb2 (ℓ : ℕ+) : qb ℓ 2 = dh ℓ (b 2) - qb ℓ 1 * b 1 := by
  have h := q_rec connB ℓ 2
  change dh ℓ (b 2) = ∑ k ∈ range (2 + 1), qb ℓ k * b (2 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb3 (ℓ : ℕ+) : qb ℓ 3 = dh ℓ (b 3) - qb ℓ 1 * b 2 - qb ℓ 2 * b 1 := by
  have h := q_rec connB ℓ 3
  change dh ℓ (b 3) = ∑ k ∈ range (3 + 1), qb ℓ k * b (3 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb4 (ℓ : ℕ+) : qb ℓ 4 = dh ℓ (b 4) - qb ℓ 1 * b 3 - qb ℓ 2 * b 2 - qb ℓ 3 * b 1 := by
  have h := q_rec connB ℓ 4
  change dh ℓ (b 4) = ∑ k ∈ range (4 + 1), qb ℓ k * b (4 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb5 (ℓ : ℕ+) : qb ℓ 5 = dh ℓ (b 5) - qb ℓ 1 * b 4 - qb ℓ 2 * b 3 - qb ℓ 3 * b 2 - qb ℓ 4 *
    b 1 := by
  have h := q_rec connB ℓ 5
  change dh ℓ (b 5) = ∑ k ∈ range (5 + 1), qb ℓ k * b (5 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb6 (ℓ : ℕ+) : qb ℓ 6 = dh ℓ (b 6) - qb ℓ 1 * b 5 - qb ℓ 2 * b 4 - qb ℓ 3 * b 3 - qb ℓ 4 *
    b 2 - qb ℓ 5 * b 1 := by
  have h := q_rec connB ℓ 6
  change dh ℓ (b 6) = ∑ k ∈ range (6 + 1), qb ℓ k * b (6 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb7 (ℓ : ℕ+) : qb ℓ 7 = dh ℓ (b 7) - qb ℓ 1 * b 6 - qb ℓ 2 * b 5 - qb ℓ 3 * b 4 - qb ℓ 4 *
    b 3 - qb ℓ 5 * b 2 - qb ℓ 6 * b 1 := by
  have h := q_rec connB ℓ 7
  change dh ℓ (b 7) = ∑ k ∈ range (7 + 1), qb ℓ k * b (7 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb8 (ℓ : ℕ+) : qb ℓ 8 = dh ℓ (b 8) - qb ℓ 1 * b 7 - qb ℓ 2 * b 6 - qb ℓ 3 * b 5 - qb ℓ 4 *
    b 4 - qb ℓ 5 * b 3 - qb ℓ 6 * b 2 - qb ℓ 7 * b 1 := by
  have h := q_rec connB ℓ 8
  change dh ℓ (b 8) = ∑ k ∈ range (8 + 1), qb ℓ k * b (8 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb9 (ℓ : ℕ+) : qb ℓ 9 = dh ℓ (b 9) - qb ℓ 1 * b 8 - qb ℓ 2 * b 7 - qb ℓ 3 * b 6 - qb ℓ 4 *
    b 5 - qb ℓ 5 * b 4 - qb ℓ 6 * b 3 - qb ℓ 7 * b 2 - qb ℓ 8 * b 1 := by
  have h := q_rec connB ℓ 9
  change dh ℓ (b 9) = ∑ k ∈ range (9 + 1), qb ℓ k * b (9 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb10 (ℓ : ℕ+) : qb ℓ 10 = dh ℓ (b 10) - qb ℓ 1 * b 9 - qb ℓ 2 * b 8 - qb ℓ 3 * b 7 - qb ℓ 4
    * b 6 - qb ℓ 5 * b 5 - qb ℓ 6 * b 4 - qb ℓ 7 * b 3 - qb ℓ 8 * b 2 - qb ℓ 9 * b 1 := by
  have h := q_rec connB ℓ 10
  change dh ℓ (b 10) = ∑ k ∈ range (10 + 1), qb ℓ k * b (10 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

end SkewExistenceAyb.CenterWitness
