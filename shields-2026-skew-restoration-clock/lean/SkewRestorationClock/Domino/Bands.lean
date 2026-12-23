/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Order.Interval.Finset.Nat

/-!
# Heads and private intervals

Formalizes `shields-2026-skew-restoration-clock.tex`, «The clock» (`sec:clock`, after `eq:flags`):
the bands `J_i = i p + [0, w]` (`0 ≤ i ≤ M`), called heads, and `I_i = i p + [w + 1, p - 1]`
(`0 ≤ i < M`), called private intervals.  The same bands at pitch `q` (heads `j q + [0, a]`) occur
in `lem:smaller`.

The bands tile `[0, M p + w]`: every position lies in exactly one head or private interval.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

/-- The head `J_i = i p + [0, w]`. -/
def head (p w i : ℕ) : Finset ℕ := Finset.Icc (i * p) (i * p + w)

/-- The private interval `I_i = i p + [w + 1, p - 1]`. -/
def privateInterval (p w i : ℕ) : Finset ℕ := Finset.Icc (i * p + w + 1) (i * p + (p - 1))

theorem mem_head {p w i n : ℕ} : n ∈ head p w i ↔ i * p ≤ n ∧ n ≤ i * p + w := by
  simp [head]

theorem mem_privateInterval {p w i n : ℕ} :
    n ∈ privateInterval p w i ↔ i * p + w + 1 ≤ n ∧ n ≤ i * p + (p - 1) := by
  simp [privateInterval]

/-- A head has `w + 1` positions. -/
theorem card_head (p w i : ℕ) : (head p w i).card = w + 1 := by
  simp only [head, Nat.card_Icc]; omega

/-- A private interval has `p - 1 - w` positions (empty when `w + 1 ≥ p`). -/
theorem card_privateInterval (p w i : ℕ) : (privateInterval p w i).card = p - 1 - w := by
  simp only [privateInterval, Nat.card_Icc]; omega

/-- Two distinct heads are disjoint when `w < p`. -/
theorem disjoint_head {p w i j : ℕ} (hw : w < p) (hij : i ≠ j) :
    Disjoint (head p w i) (head p w j) := by
  rw [Finset.disjoint_left]
  intro n hi hj
  rw [mem_head] at hi hj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : (i + 1) * p ≤ j * p := Nat.mul_le_mul_right p h
    rw [Nat.add_mul] at this; omega
  · have : (j + 1) * p ≤ i * p := Nat.mul_le_mul_right p h
    rw [Nat.add_mul] at this; omega

/-- A head and a private interval are disjoint. -/
theorem disjoint_head_private {p w i j : ℕ} (hw : w < p) :
    Disjoint (head p w i) (privateInterval p w j) := by
  rw [Finset.disjoint_left]
  intro n hi hj
  rw [mem_head] at hi
  rw [mem_privateInterval] at hj
  rcases lt_trichotomy i j with h | h | h
  · have : (i + 1) * p ≤ j * p := Nat.mul_le_mul_right p h
    rw [Nat.add_mul] at this; omega
  · subst h; omega
  · have : (j + 1) * p ≤ i * p := Nat.mul_le_mul_right p h
    rw [Nat.add_mul] at this; omega

/-- **The bands tile `[0, M p + w]`.**  For `0 < p` and `w < p`, every `n ≤ M p + w` lies in a
head `J_i` with `i ≤ M` or in a private interval `I_i` with `i < M`. -/
theorem mem_head_or_private {p w M n : ℕ} (hp : 0 < p) (hw : w < p) (hn : n ≤ M * p + w) :
    (∃ i ≤ M, n ∈ head p w i) ∨ (∃ i < M, n ∈ privateInterval p w i) := by
  have hdiv : n = n / p * p + n % p := by
    have := Nat.div_add_mod n p
    rw [mul_comm] at this
    exact this.symm
  have hmod : n % p < p := Nat.mod_lt n hp
  set i := n / p with hi
  have hmul : i * p ≤ n := by omega
  by_cases h : n % p ≤ w
  · left
    refine ⟨i, ?_, mem_head.mpr ⟨hmul, by omega⟩⟩
    by_contra hcon
    have : (M + 1) * p ≤ i * p := Nat.mul_le_mul_right p (by omega)
    rw [Nat.add_mul] at this
    omega
  · right
    refine ⟨i, ?_, mem_privateInterval.mpr ⟨by omega, by omega⟩⟩
    by_contra hcon
    have : M * p ≤ i * p := Nat.mul_le_mul_right p (by omega)
    omega

end SkewRestorationClock.Domino
