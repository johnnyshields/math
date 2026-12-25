/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# The order of `subsec:sort`

The two monotonicity facts behind `eq:sort-order`, for lists of bits at ages recorded as the set of
ages with bit one: a strict sort of two incomparable lists keeps the weighted sum and raises the
sum of squared charges, and moving a bit to a later age raises the weighted sum.
-/

namespace SkewExistenceAyb.Grids

open Finset

/-- The charge of a list on a horizon of `n` ages. -/
def charge (n : ℕ) (b : Finset ℕ) : ℤ := 2 * (b.card : ℤ) - n

/-- The weighted sum of a list: the first quantity of `eq:sort-order`, for one list and one word,
with age weight `v`. -/
def ageSum (v : ℕ → ℤ) (n : ℕ) (b : Finset ℕ) : ℤ :=
  ∑ i ∈ range n, v i * if i ∈ b then 1 else -1

/-- A sort keeps the first quantity. -/
theorem ageSum_sort (v : ℕ → ℤ) (n : ℕ) (a b : Finset ℕ) :
    ageSum v n (a ∩ b) + ageSum v n (a ∪ b) = ageSum v n a + ageSum v n b := by
  unfold ageSum
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [ha, hb]

/-- **A strict sort raises the second quantity.** -/
theorem charge_sq_sort (n : ℕ) {a b : Finset ℕ} (hab : ¬a ⊆ b) (hba : ¬b ⊆ a) :
    charge n a ^ 2 + charge n b ^ 2 < charge n (a ∩ b) ^ 2 + charge n (a ∪ b) ^ 2 := by
  have h1 : (a ∩ b).card < a.card :=
    card_lt_card ⟨inter_subset_left, fun h => hab fun x hx => (mem_inter.1 (h hx)).2⟩
  have h2 : (a ∩ b).card < b.card :=
    card_lt_card ⟨inter_subset_right, fun h => hba fun x hx => (mem_inter.1 (h hx)).1⟩
  have e := card_union_add_card_inter a b
  have e' : ((a ∪ b).card : ℤ) = a.card + b.card - (a ∩ b).card := by omega
  have p : (0 : ℤ) < ((a.card : ℤ) - (a ∩ b).card) * ((b.card : ℤ) - (a ∩ b).card) :=
    mul_pos (by omega) (by omega)
  unfold charge
  rw [e']
  nlinarith

/-- **Moving a bit to a later age raises the first quantity** when the age weight increases. -/
theorem ageSum_move {v : ℕ → ℤ} (hv : StrictMono v) {n i j : ℕ} {b : Finset ℕ} (hij : i < j)
    (hj : j < n) (hi : i ∈ b) (hjb : j ∉ b) :
    ageSum v n b < ageSum v n (insert j (b.erase i)) := by
  have e : ageSum v n (insert j (b.erase i)) = ageSum v n b + 2 * (v j - v i) := by
    have h : ∀ k ∈ range n, (v k * if k ∈ insert j (b.erase i) then 1 else -1)
        = (v k * if k ∈ b then 1 else -1) + ((if k = j then 2 * v j else 0)
          - if k = i then 2 * v i else 0) := by
      intro k _
      rcases eq_or_ne k j with rfl | kj
      · have ki : k ≠ i := hij.ne'
        simp [hjb, ki]
        ring
      rcases eq_or_ne k i with rfl | ki
      · simp [kj, hi]
        ring
      simp [kj, ki]
    unfold ageSum
    rw [sum_congr rfl h, sum_add_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq',
      ite_eq_left (mem_range.2 hj), ite_eq_left (mem_range.2 (hij.trans hj))]
    ring
  have := hv hij
  omega

end SkewExistenceAyb.Grids
