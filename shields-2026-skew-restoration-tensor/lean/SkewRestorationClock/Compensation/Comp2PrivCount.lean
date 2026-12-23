/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PrivCount.lean (dependency closure of the cell admission)
import SkewRestorationClock.Compensation.Comp2PrivDefs

/-!
# Counting selected positions on a periodic prefix

For `S ⊆ [0, p)` and the prefix `[0, M p]`, the number of positions `k ≠ 0` with `k mod p ∈ S` is
`M |S|`.  Hence a reading with `|C| = |I|` is balanced at every prefix `m = M p`
(`NeutralReading.spec` applies there).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open Finset

/-- One period of a periodic indicator sums to `|S|`. -/
theorem sum_range_mem {p : ℕ} (S : Finset ℕ) (hS : ∀ r ∈ S, r < p) :
    ∑ x ∈ range p, (if x ∈ S then 1 else 0) = S.card := by
  rw [← Finset.card_filter]
  congr 1
  ext r
  simp only [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨hS r h, h⟩⟩

/-- The sum of a periodic indicator over `M` full periods. -/
theorem sum_range_periodic {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (hS : ∀ r ∈ S, r < p) (M : ℕ) :
    ∑ k ∈ range (M * p), (if k % p ∈ S then 1 else 0) = M * S.card := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have : ∀ x ∈ range p, (if (M * p + x) % p ∈ S then 1 else 0) = (if x ∈ S then 1 else 0) := by
      intro x hx
      have hx' : x < p := mem_range.mp hx
      have : (M * p + x) % p = x := by
        rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hx'
      rw [this]
    rw [Finset.sum_congr rfl this, sum_range_mem S hS]
    ring

/-- **Balance of a periodic selection at a whole number of periods.** -/
theorem card_filter_periodic {p : ℕ} (hp : 0 < p) (S : Finset ℕ) (hS : ∀ r ∈ S, r < p) (M : ℕ) :
    (Finset.univ.filter fun k : Fin (M * p + 1) => k ≠ 0 ∧ (k : ℕ) % p ∈ S).card = M * S.card := by
  rw [Finset.card_filter]
  have h1 : ∀ k : Fin (M * p + 1),
      (if (k ≠ 0 ∧ (k : ℕ) % p ∈ S) then 1 else 0) =
        (fun n : ℕ => if (n ≠ 0 ∧ n % p ∈ S) then 1 else 0) (k : ℕ) := by
    intro k
    have : k ≠ 0 ↔ (k : ℕ) ≠ 0 := by
      constructor
      · intro h h'; exact h (Fin.ext (by simpa using h'))
      · intro h h'; exact h (by simp [h'])
    simp only [this]
  rw [Finset.sum_congr rfl (fun k _ => h1 k),
    Fin.sum_univ_eq_sum_range (fun n : ℕ => if (n ≠ 0 ∧ n % p ∈ S) then 1 else 0) (M * p + 1)]
  set g : ℕ → ℕ := fun n => if n % p ∈ S then 1 else 0 with hg
  have hA : ∑ k ∈ range (M * p + 1), (if (k ≠ 0 ∧ k % p ∈ S) then 1 else 0) =
      ∑ k ∈ range (M * p), g (k + 1) := by
    rw [Finset.sum_range_succ']
    simp [hg]
  have hB : ∑ k ∈ range (M * p + 1), g k = ∑ k ∈ range (M * p), g (k + 1) + g 0 :=
    Finset.sum_range_succ' g _
  have hC : ∑ k ∈ range (M * p + 1), g k = ∑ k ∈ range (M * p), g k + g (M * p) :=
    Finset.sum_range_succ g _
  have hgM : g (M * p) = g 0 := by
    simp only [hg]; rw [Nat.mul_mod_left, Nat.zero_mod]
  have hP : ∑ k ∈ range (M * p), g k = M * S.card := sum_range_periodic hp S hS M
  rw [hA]
  omega

end SkewRestorationClock.Compensation
