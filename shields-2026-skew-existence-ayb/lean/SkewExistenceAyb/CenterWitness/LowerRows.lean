/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CenterWitness.LowerDiagrams
import SkewExistenceAyb.CenterWitness.Inputs

/-!
# The differentiated rows of the lower instance

The inputs of `om.E` and of its turn solve triangular tests with unit pivots, so they are
polynomials in the letters.  `R n ℓ` is the derivative by `h_ℓ` of the row `n`.
-/

-- The rows are computed by one uniform tactic script, not every step of which is needed in
-- every case.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace SkewExistenceAyb.CenterWitness.Lower

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.CellsSec Finset
open PowerSeries (coeff)

theorem connA : IsConnectedSkew (om.compose cell) := om_legal.isConnectedSkew_compose
    cell_connected

theorem connB : IsConnectedSkew (om.rotate.compose cell) :=
  (MarkedInner.isLegal_rotate om_legal).isConnectedSkew_compose cell_connected

/-- The input of `om.E`. -/
noncomputable def a : ℕ → HField := uA connA

/-- The input of the turn of `om.E`. -/
noncomputable def b : ℕ → HField := uA connB

theorem a_zero : a 0 = 1 := (isInput_uA connA).head
theorem b_zero : b 0 = 1 := (isInput_uA connB).head

noncomputable def qa (ℓ : ℕ+) (n : ℕ) : HField := coeff n (qS connA ℓ)
noncomputable def qb (ℓ : ℕ+) (n : ℕ) : HField := coeff n (qS connB ℓ)

/-- The row `n` of the comparison of `b` with `a`, differentiated by `h_ℓ`. -/
noncomputable def R (n : ℕ) (ℓ : ℕ+) : HField := qb ℓ n - qa ℓ n

theorem a1_eq : a 1 = 0 := by
  refine (isInput_uA connA).support _ ?_
  rw [om_compose_cell]
  decide +kernel

theorem a4_eq : a 4 = 0 := by
  refine (isInput_uA connA).support _ ?_
  rw [om_compose_cell]
  decide +kernel

theorem a5_eq : a 5 = 0 := by
  refine (isInput_uA connA).support _ ?_
  rw [om_compose_cell]
  decide +kernel

theorem ta (x : ℕ) (hx : x ∈ boundaryX om.E) (ne : x ≠ span om.E) : heat a x = 0 :=
  (isInput_uA connA).test x (by rwa [om_compose_cell]) (by rwa [om_compose_cell])

theorem b3_eq : b 3 = 0 := by
  refine (isInput_uA connB).support _ ?_
  rw [om_rotate_compose_cell]
  decide +kernel

theorem b4_eq : b 4 = 0 := by
  refine (isInput_uA connB).support _ ?_
  rw [om_rotate_compose_cell]
  decide +kernel

theorem b7_eq : b 7 = 0 := by
  refine (isInput_uA connB).support _ ?_
  rw [om_rotate_compose_cell]
  decide +kernel

theorem tb (x : ℕ) (hx : x ∈ boundaryX om.rotate.E) (ne : x ≠ span om.rotate.E) : heat b x = 0 :=
  (isInput_uA connB).test x (by rwa [om_rotate_compose_cell]) (by rwa [om_rotate_compose_cell])

theorem a2_eq : a 2 = -(hK 2) := by
  have e := ta 2 (by decide +kernel) (by decide +kernel)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      a1_eq]
    at e
  linear_combination e

theorem da2 (ℓ : ℕ+) : dh ℓ (a 2)
    = -(if (ℓ : ℕ) ≤ 2 then a (2 - ℓ) else 0) := by
  have e := heat_dh (ta 2 (by decide +kernel) (by decide +kernel)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
    dh_one, a1_eq, dh_zero]
    at e
  linear_combination e

theorem a3_eq : a 3 = -(hK 3 + hK 1 * a 2) := by
  have e := ta 3 (by decide +kernel) (by decide +kernel)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      a1_eq]
    at e
  linear_combination e

theorem da3 (ℓ : ℕ+) : dh ℓ (a 3)
    = -(if (ℓ : ℕ) ≤ 3 then a (3 - ℓ) else 0) - hK 1 * dh ℓ (a 2) := by
  have e := heat_dh (ta 3 (by decide +kernel) (by decide +kernel)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
    dh_one, a1_eq, dh_zero]
    at e
  linear_combination e

theorem a6_eq : a 6 = -(hK 6 + hK 4 * a 2 + hK 3 * a 3) := by
  have e := ta 6 (by decide +kernel) (by decide +kernel)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      a1_eq, a4_eq, a5_eq]
    at e
  linear_combination e

theorem da6 (ℓ : ℕ+) : dh ℓ (a 6)
    = -(if (ℓ : ℕ) ≤ 6 then a (6 - ℓ) else 0) - hK 4 * dh ℓ (a 2) - hK 3 * dh ℓ (a 3) := by
  have e := heat_dh (ta 6 (by decide +kernel) (by decide +kernel)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
    dh_one, a1_eq, a4_eq, a5_eq, dh_zero]
    at e
  linear_combination e

theorem a7_eq : a 7 = -(hK 7 + hK 5 * a 2 + hK 4 * a 3 + hK 1 * a 6) := by
  have e := ta 7 (by decide +kernel) (by decide +kernel)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
      a1_eq, a4_eq, a5_eq]
    at e
  linear_combination e

theorem da7 (ℓ : ℕ+) : dh ℓ (a 7)
    = -(if (ℓ : ℕ) ≤ 7 then a (7 - ℓ) else 0) - hK 5 * dh ℓ (a 2) - hK 4 * dh ℓ (a 3) - hK 1 *
        dh ℓ (a 6) := by
  have e := heat_dh (ta 7 (by decide +kernel) (by decide +kernel)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, a_zero,
    dh_one, a1_eq, a4_eq, a5_eq, dh_zero]
    at e
  linear_combination e

theorem da1 (ℓ : ℕ+) : dh ℓ (a 1) = 0 := by rw [a1_eq, dh_zero]

theorem da4 (ℓ : ℕ+) : dh ℓ (a 4) = 0 := by rw [a4_eq, dh_zero]

theorem da5 (ℓ : ℕ+) : dh ℓ (a 5) = 0 := by rw [a5_eq, dh_zero]

theorem b1_eq : b 1 = -(hK 1) := by
  have e := tb 1 (by decide +kernel) (by decide +kernel)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero]
    at e
  linear_combination e

theorem db1 (ℓ : ℕ+) : dh ℓ (b 1)
    = -(if (ℓ : ℕ) ≤ 1 then b (1 - ℓ) else 0) := by
  have e := heat_dh (tb 1 (by decide +kernel) (by decide +kernel)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
    dh_one]
    at e
  linear_combination e

theorem b2_eq : b 2 = -(hK 2 + hK 1 * b 1) := by
  have e := tb 2 (by decide +kernel) (by decide +kernel)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero]
    at e
  linear_combination e

theorem db2 (ℓ : ℕ+) : dh ℓ (b 2)
    = -(if (ℓ : ℕ) ≤ 2 then b (2 - ℓ) else 0) - hK 1 * dh ℓ (b 1) := by
  have e := heat_dh (tb 2 (by decide +kernel) (by decide +kernel)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
    dh_one]
    at e
  linear_combination e

theorem b5_eq : b 5 = -(hK 5 + hK 4 * b 1 + hK 3 * b 2) := by
  have e := tb 5 (by decide +kernel) (by decide +kernel)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      b3_eq, b4_eq]
    at e
  linear_combination e

theorem db5 (ℓ : ℕ+) : dh ℓ (b 5)
    = -(if (ℓ : ℕ) ≤ 5 then b (5 - ℓ) else 0) - hK 4 * dh ℓ (b 1) - hK 3 * dh ℓ (b 2) := by
  have e := heat_dh (tb 5 (by decide +kernel) (by decide +kernel)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
    dh_one, b3_eq, b4_eq, dh_zero]
    at e
  linear_combination e

theorem b6_eq : b 6 = -(hK 6 + hK 5 * b 1 + hK 4 * b 2 + hK 1 * b 5) := by
  have e := tb 6 (by decide +kernel) (by decide +kernel)
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
      b3_eq, b4_eq]
    at e
  linear_combination e

theorem db6 (ℓ : ℕ+) : dh ℓ (b 6)
    = -(if (ℓ : ℕ) ≤ 6 then b (6 - ℓ) else 0) - hK 5 * dh ℓ (b 1) - hK 4 * dh ℓ (b 2) - hK 1 *
        dh ℓ (b 5) := by
  have e := heat_dh (tb 6 (by decide +kernel) (by decide +kernel)) ℓ
  simp only [heat, sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, hK_zero, b_zero,
    dh_one, b3_eq, b4_eq, dh_zero]
    at e
  linear_combination e

theorem db3 (ℓ : ℕ+) : dh ℓ (b 3) = 0 := by rw [b3_eq, dh_zero]

theorem db4 (ℓ : ℕ+) : dh ℓ (b 4) = 0 := by rw [b4_eq, dh_zero]

theorem db7 (ℓ : ℕ+) : dh ℓ (b 7) = 0 := by rw [b7_eq, dh_zero]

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

theorem qa5 (ℓ : ℕ+) : qa ℓ 5 = dh ℓ (a 5) - qa ℓ 1 * a 4 - qa ℓ 2 * a 3 - qa ℓ 3 * a 2 - qa ℓ 4
    * a 1 := by
  have h := q_rec connA ℓ 5
  change dh ℓ (a 5) = ∑ k ∈ range (5 + 1), qa ℓ k * a (5 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa6 (ℓ : ℕ+) : qa ℓ 6 = dh ℓ (a 6) - qa ℓ 1 * a 5 - qa ℓ 2 * a 4 - qa ℓ 3 * a 3 - qa ℓ 4
    * a 2 - qa ℓ 5 * a 1 := by
  have h := q_rec connA ℓ 6
  change dh ℓ (a 6) = ∑ k ∈ range (6 + 1), qa ℓ k * a (6 - k) at h
  have z : qa ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, a_zero, z] at h
  linear_combination -h

theorem qa7 (ℓ : ℕ+) : qa ℓ 7 = dh ℓ (a 7) - qa ℓ 1 * a 6 - qa ℓ 2 * a 5 - qa ℓ 3 * a 4 - qa ℓ 4
    * a 3 - qa ℓ 5 * a 2 - qa ℓ 6 * a 1 := by
  have h := q_rec connA ℓ 7
  change dh ℓ (a 7) = ∑ k ∈ range (7 + 1), qa ℓ k * a (7 - k) at h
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

theorem qb5 (ℓ : ℕ+) : qb ℓ 5 = dh ℓ (b 5) - qb ℓ 1 * b 4 - qb ℓ 2 * b 3 - qb ℓ 3 * b 2 - qb ℓ 4
    * b 1 := by
  have h := q_rec connB ℓ 5
  change dh ℓ (b 5) = ∑ k ∈ range (5 + 1), qb ℓ k * b (5 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb6 (ℓ : ℕ+) : qb ℓ 6 = dh ℓ (b 6) - qb ℓ 1 * b 5 - qb ℓ 2 * b 4 - qb ℓ 3 * b 3 - qb ℓ 4
    * b 2 - qb ℓ 5 * b 1 := by
  have h := q_rec connB ℓ 6
  change dh ℓ (b 6) = ∑ k ∈ range (6 + 1), qb ℓ k * b (6 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem qb7 (ℓ : ℕ+) : qb ℓ 7 = dh ℓ (b 7) - qb ℓ 1 * b 6 - qb ℓ 2 * b 5 - qb ℓ 3 * b 4 - qb ℓ 4
    * b 3 - qb ℓ 5 * b 2 - qb ℓ 6 * b 1 := by
  have h := q_rec connB ℓ 7
  change dh ℓ (b 7) = ∑ k ∈ range (7 + 1), qb ℓ k * b (7 - k) at h
  have z : qb ℓ 0 = 0 := q_zero _ ℓ
  simp only [sum_range_succ, sum_range_zero, Nat.reduceSub, Nat.sub_self, b_zero, z] at h
  linear_combination -h

theorem R1_high (ℓ : ℕ+) (h : 1 < (ℓ : ℕ)) : R 1 ℓ = 0 := by
  have n : ∀ x ≤ 1, ¬ (ℓ : ℕ) ≤ x := fun x hx => by omega
  simp only [R, qa1,
    qb1,
    da1,
    db1]
  simp [n 1 (by omega)]

theorem R1_1 : R 1 1 = -1 := by
  simp only [R, qa1,
    qb1,
    da1,
    db1]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R2_high (ℓ : ℕ+) (h : 2 < (ℓ : ℕ)) : R 2 ℓ = 0 := by
  have n : ∀ x ≤ 2, ¬ (ℓ : ℕ) ≤ x := fun x hx => by omega
  simp only [R, qa1, qa2,
    qb1, qb2,
    da1, da2,
    db1, db2]
  simp [n 1 (by omega),
    n 2 (by omega)]

theorem R2_1 : R 2 1 = hK 1 := by
  simp only [R, qa1, qa2,
    qb1, qb2,
    da1, da2,
    db1, db2]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R2_2 : R 2 2 = 0 := by
  simp only [R, qa1, qa2,
    qb1, qb2,
    da1, da2,
    db1, db2]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R3_high (ℓ : ℕ+) (h : 3 < (ℓ : ℕ)) : R 3 ℓ = 0 := by
  have n : ∀ x ≤ 3, ¬ (ℓ : ℕ) ≤ x := fun x hx => by omega
  simp only [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3]
  simp [n 1 (by omega),
    n 2 (by omega),
    n 3 (by omega)]

theorem R3_1 : R 3 1 = 2*hK 1 ^ 2 - 2*hK 2 := by
  simp only [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R3_2 : R 3 2 = -2*hK 1 := by
  simp only [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R3_3 : R 3 3 = 1 := by
  simp only [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R4_high (ℓ : ℕ+) (h : 4 < (ℓ : ℕ)) : R 4 ℓ = 0 := by
  have n : ∀ x ≤ 4, ¬ (ℓ : ℕ) ≤ x := fun x hx => by omega
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4]
  simp [n 1 (by omega),
    n 2 (by omega),
    n 3 (by omega),
    n 4 (by omega)]

theorem R4_1 : R 4 1 = hK 1 ^ 3 := by
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R4_2 : R 4 2 = 0 := by
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R4_3 : R 4 3 = 0 := by
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R4_4 : R 4 4 = 0 := by
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R5_high (ℓ : ℕ+) (h : 5 < (ℓ : ℕ)) : R 5 ℓ = 0 := by
  have n : ∀ x ≤ 5, ¬ (ℓ : ℕ) ≤ x := fun x hx => by omega
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5]
  simp [n 1 (by omega),
    n 2 (by omega),
    n 3 (by omega),
    n 4 (by omega),
    n 5 (by omega)]

theorem R5_1 : R 5 1 = -hK 1 ^ 4 + 3*hK 1 ^ 2*hK 2 - 2*hK 1*hK 3 - 2*hK 2 ^ 2 + hK 4 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R5_2 : R 5 2 = hK 1 ^ 3 - 4*hK 1*hK 2 + 2*hK 3 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R5_3 : R 5 3 = -hK 1 ^ 2 + 2*hK 2 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R5_4 : R 5 4 = hK 1 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R5_5 : R 5 5 = -1 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R6_high (ℓ : ℕ+) (h : 6 < (ℓ : ℕ)) : R 6 ℓ = 0 := by
  have n : ∀ x ≤ 6, ¬ (ℓ : ℕ) ≤ x := fun x hx => by omega
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6,
    qb1, qb2, qb3, qb4, qb5, qb6,
    da1, da2, da3, da4, da5, da6,
    db1, db2, db3, db4, db5, db6]
  simp [n 1 (by omega),
    n 2 (by omega),
    n 3 (by omega),
    n 4 (by omega),
    n 5 (by omega),
    n 6 (by omega)]

theorem R6_1 : R 6 1 = -2*hK 1 ^ 5 + 4*hK 1 ^ 3*hK 2 - 2*hK 1*hK 4 + hK 5 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6,
    qb1, qb2, qb3, qb4, qb5, qb6,
    da1, da2, da3, da4, da5, da6,
    db1, db2, db3, db4, db5, db6]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R6_2 : R 6 2 = hK 1 ^ 4 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6,
    qb1, qb2, qb3, qb4, qb5, qb6,
    da1, da2, da3, da4, da5, da6,
    db1, db2, db3, db4, db5, db6]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R6_3 : R 6 3 = -hK 3 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6,
    qb1, qb2, qb3, qb4, qb5, qb6,
    da1, da2, da3, da4, da5, da6,
    db1, db2, db3, db4, db5, db6]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R6_4 : R 6 4 = -hK 1 ^ 2 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6,
    qb1, qb2, qb3, qb4, qb5, qb6,
    da1, da2, da3, da4, da5, da6,
    db1, db2, db3, db4, db5, db6]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R6_5 : R 6 5 = hK 1 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6,
    qb1, qb2, qb3, qb4, qb5, qb6,
    da1, da2, da3, da4, da5, da6,
    db1, db2, db3, db4, db5, db6]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R6_6 : R 6 6 = 0 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6,
    qb1, qb2, qb3, qb4, qb5, qb6,
    da1, da2, da3, da4, da5, da6,
    db1, db2, db3, db4, db5, db6]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R7_high (ℓ : ℕ+) (h : 7 < (ℓ : ℕ)) : R 7 ℓ = 0 := by
  have n : ∀ x ≤ 7, ¬ (ℓ : ℕ) ≤ x := fun x hx => by omega
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7,
    da1, da2, da3, da4, da5, da6, da7,
    db1, db2, db3, db4, db5, db6, db7]
  simp [n 1 (by omega),
    n 2 (by omega),
    n 3 (by omega),
    n 4 (by omega),
    n 5 (by omega),
    n 6 (by omega),
    n 7 (by omega)]

theorem R7_1 : R 7 1 = -hK 1 ^ 6 + 4*hK 1 ^ 3*hK 3 + 3*hK 1 ^ 2*hK 2 ^ 2 - 6*hK 1 ^ 2*hK 4 -
    6*hK 1*hK 2*hK 3 + 4*hK 1*hK 5 - 2*hK 2 ^ 3 + 4*hK 2*hK 4 + hK 3 ^ 2 - 2*hK 6 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7,
    da1, da2, da3, da4, da5, da6, da7,
    db1, db2, db3, db4, db5, db6, db7]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R7_2 : R 7 2 = 2*hK 1 ^ 3*hK 2 - 3*hK 1 ^ 2*hK 3 - 6*hK 1*hK 2 ^ 2 + 4*hK 1*hK 4 + 4*hK
    2*hK 3 - 2*hK 5 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7,
    da1, da2, da3, da4, da5, da6, da7,
    db1, db2, db3, db4, db5, db6, db7]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R7_3 : R 7 3 = hK 1 ^ 4 - 3*hK 1 ^ 2*hK 2 + 2*hK 1*hK 3 + 2*hK 2 ^ 2 - hK 4 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7,
    da1, da2, da3, da4, da5, da6, da7,
    db1, db2, db3, db4, db5, db6, db7]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R7_4 : R 7 4 = -2*hK 1 ^ 3 + 4*hK 1*hK 2 - hK 3 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7,
    da1, da2, da3, da4, da5, da6, da7,
    db1, db2, db3, db4, db5, db6, db7]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R7_5 : R 7 5 = 2*hK 1 ^ 2 - 2*hK 2 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7,
    da1, da2, da3, da4, da5, da6, da7,
    db1, db2, db3, db4, db5, db6, db7]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R7_6 : R 7 6 = -2*hK 1 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7,
    da1, da2, da3, da4, da5, da6, da7,
    db1, db2, db3, db4, db5, db6, db7]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

theorem R7_7 : R 7 7 = 1 := by
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7,
    da1, da2, da3, da4, da5, da6, da7,
    db1, db2, db3, db4, db5, db6, db7]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a3_eq, a4_eq, a5_eq, a6_eq, a7_eq, b1_eq, b2_eq,
      b3_eq, b4_eq, b5_eq, b6_eq, b7_eq]
  try ring

end SkewExistenceAyb.CenterWitness.Lower
