/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CenterWitness.Solve

/-!
# The differentiated rows of the comparison of `om.E` with its turn

`R n ℓ` is the derivative by `h_ℓ` of the row `n`.  It vanishes on the odd rows `n ≤ 5` and at
`ℓ ≥ n + 2`; the rows `2`, `4` are listed, and the rows `7`, …, `10` at the letter `h₆`.
-/

-- The rows are computed by one uniform tactic script, not every step of which is needed in
-- every case.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace SkewExistenceAyb.CenterWitness

theorem R1_1 : R 1 1 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1,
    qb1,
    da1,
    db1,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R1_2 : R 1 2 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1,
    qb1,
    da1,
    db1,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R1_3 : R 1 3 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1,
    qb1,
    da1,
    db1,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R1_4 : R 1 4 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1,
    qb1,
    da1,
    db1,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R1_5 : R 1 5 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1,
    qb1,
    da1,
    db1,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R1_6 : R 1 6 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1,
    qb1,
    da1,
    db1,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R2_1 : R 2 1 = (2 * hK 1 ^ 3 - hK 3) / hK 1 ^ 2 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2,
    qb1, qb2,
    da1, da2,
    db1, db2,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R2_2 : R 2 2 = -2 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2,
    qb1, qb2,
    da1, da2,
    db1, db2,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R2_3 : R 2 3 = 1 / hK 1 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2,
    qb1, qb2,
    da1, da2,
    db1, db2,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R2_4 : R 2 4 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2,
    qb1, qb2,
    da1, da2,
    db1, db2,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R2_5 : R 2 5 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2,
    qb1, qb2,
    da1, da2,
    db1, db2,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R2_6 : R 2 6 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2,
    qb1, qb2,
    da1, da2,
    db1, db2,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R3_1 : R 3 1 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R3_2 : R 3 2 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R3_3 : R 3 3 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R3_4 : R 3 4 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R3_5 : R 3 5 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R3_6 : R 3 6 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R4_1 : R 4 1 = -(2 * hK 1 ^ 6 - 4 * hK 1 ^ 4 * hK 2 + 2 * hK 1 ^ 3 * hK 3 - hK 1 * hK 5
      + hK 3 ^ 2) / hK 1 ^ 3 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R4_2 : R 4 2 = 2 * (hK 1 ^ 2 - hK 2) := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R4_3 : R 4 3 = -(2 * hK 1 ^ 3 - hK 3) / hK 1 ^ 2 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R4_4 : R 4 4 = 2 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R4_5 : R 4 5 = -(1 / hK 1) := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R4_6 : R 4 6 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R5_1 : R 5 1 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R5_2 : R 5 2 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R5_3 : R 5 3 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R5_4 : R 5 4 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R5_5 : R 5 5 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R5_6 : R 5 6 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R1_high (ℓ : ℕ+) (hℓ : 3 ≤ (ℓ : ℕ)) : R 1 ℓ = 0 := by
  have n1 : ¬ (ℓ : ℕ) ≤ 1 := by omega
  simp [R, qa1,
    qb1,
    da1,
    db1,
    n1]

theorem R2_high (ℓ : ℕ+) (hℓ : 4 ≤ (ℓ : ℕ)) : R 2 ℓ = 0 := by
  have n1 : ¬ (ℓ : ℕ) ≤ 1 := by omega
  have n2 : ¬ (ℓ : ℕ) ≤ 2 := by omega
  have n3 : ¬ (ℓ : ℕ) ≤ 3 := by omega
  simp [R, qa1, qa2,
    qb1, qb2,
    da1, da2,
    db1, db2,
    n1, n2, n3]

theorem R3_high (ℓ : ℕ+) (hℓ : 5 ≤ (ℓ : ℕ)) : R 3 ℓ = 0 := by
  have n1 : ¬ (ℓ : ℕ) ≤ 1 := by omega
  have n2 : ¬ (ℓ : ℕ) ≤ 2 := by omega
  have n3 : ¬ (ℓ : ℕ) ≤ 3 := by omega
  simp [R, qa1, qa2, qa3,
    qb1, qb2, qb3,
    da1, da2, da3,
    db1, db2, db3,
    n1, n2, n3]

theorem R4_high (ℓ : ℕ+) (hℓ : 6 ≤ (ℓ : ℕ)) : R 4 ℓ = 0 := by
  have n1 : ¬ (ℓ : ℕ) ≤ 1 := by omega
  have n2 : ¬ (ℓ : ℕ) ≤ 2 := by omega
  have n3 : ¬ (ℓ : ℕ) ≤ 3 := by omega
  have n4 : ¬ (ℓ : ℕ) ≤ 4 := by omega
  have n5 : ¬ (ℓ : ℕ) ≤ 5 := by omega
  simp [R, qa1, qa2, qa3, qa4,
    qb1, qb2, qb3, qb4,
    da1, da2, da3, da4,
    db1, db2, db3, db4,
    n1, n2, n3, n4, n5]

theorem R5_high (ℓ : ℕ+) (hℓ : 7 ≤ (ℓ : ℕ)) : R 5 ℓ = 0 := by
  have n1 : ¬ (ℓ : ℕ) ≤ 1 := by omega
  have n2 : ¬ (ℓ : ℕ) ≤ 2 := by omega
  have n3 : ¬ (ℓ : ℕ) ≤ 3 := by omega
  have n4 : ¬ (ℓ : ℕ) ≤ 4 := by omega
  have n5 : ¬ (ℓ : ℕ) ≤ 5 := by omega
  simp [R, qa1, qa2, qa3, qa4, qa5,
    qb1, qb2, qb3, qb4, qb5,
    da1, da2, da3, da4, da5,
    db1, db2, db3, db4, db5,
    n1, n2, n3, n4, n5]

theorem R6_high (ℓ : ℕ+) (hℓ : 8 ≤ (ℓ : ℕ)) : R 6 ℓ = 0 := by
  have n1 : ¬ (ℓ : ℕ) ≤ 1 := by omega
  have n2 : ¬ (ℓ : ℕ) ≤ 2 := by omega
  have n3 : ¬ (ℓ : ℕ) ≤ 3 := by omega
  have n4 : ¬ (ℓ : ℕ) ≤ 4 := by omega
  have n5 : ¬ (ℓ : ℕ) ≤ 5 := by omega
  have n6 : ¬ (ℓ : ℕ) ≤ 6 := by omega
  simp [R, qa1, qa2, qa3, qa4, qa5, qa6,
    qb1, qb2, qb3, qb4, qb5, qb6,
    da1, da2, da3, da4, da5, da6,
    db1, db2, db3, db4, db5, db6,
    n1, n2, n3, n4, n5, n6]

theorem R7_6 : R 7 6 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7,
    da1, da2, da3, da4, da5, da6, da7,
    db1, db2, db3, db4, db5, db6, db7,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R8_6 : R 8 6 = -2 * hK 1 ^ 2 + 2 * hK 2 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7, qa8,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7, qb8,
    da1, da2, da3, da4, da5, da6, da7, da8,
    db1, db2, db3, db4, db5, db6, db7, db8,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R9_6 : R 9 6 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7, qa8, qa9,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7, qb8, qb9,
    da1, da2, da3, da4, da5, da6, da7, da8, da9,
    db1, db2, db3, db4, db5, db6, db7, db8, db9,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R10_6 : R 10 6 = 2 * (hK 1 ^ 4 - 3 * hK 1 ^ 2 * hK 2 + 2 * hK 1 * hK 3
      + hK 2 ^ 2 - hK 4) := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7, qa8, qa9, qa10,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7, qb8, qb9, qb10,
    da1, da2, da3, da4, da5, da6, da7, da8, da9, da10,
    db1, db2, db3, db4, db5, db6, db7, db8, db9, db10,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

theorem R9_5 : R 9 5 = 0 := by
  have h := hK_one_ne
  simp only [R, qa1, qa2, qa3, qa4, qa5, qa6, qa7, qa8, qa9,
    qb1, qb2, qb3, qb4, qb5, qb6, qb7, qb8, qb9,
    da1, da2, da3, da4, da5, da6, da7, da8, da9,
    db1, db2, db3, db4, db5, db6, db7, db8, db9,
    da3, da9, db5, db11]
  norm_num [a_zero, b_zero, a1_eq, a2_eq, a_three, a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq,
      b_five,
    a_nine, b_eleven]
  all_goals field_simp
  all_goals ring

end SkewExistenceAyb.CenterWitness
