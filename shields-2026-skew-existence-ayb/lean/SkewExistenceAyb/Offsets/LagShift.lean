/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagSlice

/-!
# `eq:retained-shift` from the cyclic equation

The last step of the derivation of `eq:retained-shift` in the proof of `lem:lag-slice`: once the
equation at `2n + a + t + s` holds with every list replaced by its `b`-cycle, the coefficients
with an exponent on `b` drop out, and the two cyclic values become a difference.  The replacement
of the lists by their cycles (`eq:reflected-landing` to `eq:paired-lag-error`) is a hypothesis.
-/

namespace SkewExistenceAyb.Offsets

open Finset

variable {K : Type*} [Field K]

/-- **`eq:retained-shift`** from the equation with cyclic lists.  `T` is the whole coefficient,
`D` the retained one, and `post` says that a coefficient at exponent zero has its cost on `b`. -/
theorem retained_shift_of_cyclic {b n t : ℕ} {a : ℤ} {T D F : ℕ → ℤ → K} (bn : b ∣ n)
    (bt : b ∣ t) (periodic : ∀ v x, F v (x + b) = F v x)
    (odd : ∀ v x, F v x = -F v (-a - v - x))
    (kept : ∀ α i, D α i = if (b : ℤ) ∣ i ∨ (b : ℤ) ∣ i + α then 0 else T α i)
    (post : ∀ α, T α 0 ≠ 0 → b ∣ α) {s : ℕ} {i j k : ℤ} (sum : i + j + k = (n : ℤ) - a - t - s)
    (hi : ¬(b : ℤ) ∣ i ∨ i = 0) (hj : ¬(b : ℤ) ∣ j ∨ j = 0) (hk : ¬(b : ℤ) ∣ k ∨ k = 0)
    (full : ∑ α ∈ range (s + 1), T α i * (F (s - α) j + F (s - α) k)
      + ∑ α ∈ range (s + 1), T α j * (F (s - α) k + F (s - α) i)
      + ∑ α ∈ range (s + 1), T α k * (F (s - α) i + F (s - α) j) = 0) :
    retainedTerm D F t s i j + retainedTerm D F t s j k + retainedTerm D F t s k i = 0 := by
  have bn' : (b : ℤ) ∣ n := Int.natCast_dvd_natCast.2 bn
  have bt' : (b : ℤ) ∣ t := Int.natCast_dvd_natCast.2 bt
  have congr : ∀ v (x y : ℤ), (b : ℤ) ∣ y - x → F v y = F v x := by
    intro v x y ⟨m, hm⟩
    have per : Function.Periodic (F v) (b : ℤ) := periodic v
    rw [show y = x + m * b by rw [mul_comm]; omega]
    exact per.int_mul m x
  have one : ∀ p q r : ℤ, p + q + r = (n : ℤ) - a - t - s → (¬(b : ℤ) ∣ p ∨ p = 0) →
      ∑ α ∈ range (s + 1), T α p * (F (s - α) q + F (s - α) r) = retainedTerm D F t s p q := by
    intro p q r e hp
    refine sum_congr rfl fun α hα => ?_
    have αs : α ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hα)
    have cast : ((s - α : ℕ) : ℤ) = s - α := Nat.cast_sub αs
    have third : F (s - α) r = -F (s - α) (q + p + t + α) := by
      rw [odd (s - α) r]
      congr 1
      refine congr _ _ _ ?_
      rw [show -a - ((s - α : ℕ) : ℤ) - r - (q + p + t + α) = -(n : ℤ) by
        rw [cast]; linear_combination -e]
      exact dvd_neg.2 bn'
    rw [third, ← sub_eq_add_neg, kept α p]
    split_ifs with del
    swap
    · rfl
    rw [zero_mul]
    by_cases z : T α p = 0
    · rw [z, zero_mul]
    have shift : (b : ℤ) ∣ p + α := by
      rcases del with c | c
      · rcases hp with hp | rfl
        · exact absurd c hp
        · rw [zero_add]
          exact Int.natCast_dvd_natCast.2 (post α z)
      · exact c
    rw [congr (s - α) q (q + p + t + α) (by
      rw [show q + p + t + α - q = (p + α) + t by ring]
      exact dvd_add shift bt'), sub_self, mul_zero]
  rw [← one i j k sum hi, ← one j k i (by linear_combination sum) hj,
    ← one k i j (by linear_combination sum) hk]
  exact full

end SkewExistenceAyb.Offsets
