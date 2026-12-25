/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Linked

/-!
# `subsec:cutoff-selection`: the common period of `V_0`

The periods `P` and `y`, one for every active site of a counted score, give the period
`gcd (P, y)`: this is `L` before the terminal test and the gcd with the terminal sites after it.
-/

namespace SkewExistenceAyb.Cutoffs

open Finset SkewExistenceAyb.History

/-- Two periods give their gcd. -/
theorem periodic_gcd {α : Type*} {f : ℤ → α} {a b : ℕ} (ha : Function.Periodic f (a : ℤ))
    (hb : Function.Periodic f (b : ℤ)) : Function.Periodic f (Nat.gcd a b : ℤ) := by
  have e : (Nat.gcd a b : ℤ) = a * Nat.gcdA a b + b * Nat.gcdB a b := Nat.gcd_eq_gcd_ab a b
  intro x
  have h1 := ha.int_mul (Nat.gcdA a b)
  have h2 := hb.int_mul (Nat.gcdB a b)
  rw [Int.cast_id, mul_comm] at h1 h2
  rw [e, ← add_assoc, h2, h1]

/-- Periods over a finite set give the gcd with a further period. -/
theorem periodic_finset_gcd {α : Type*} {f : ℤ → α} {P : ℕ} (hP : Function.Periodic f (P : ℤ))
    (T : Finset ℕ) (hT : ∀ y ∈ T, Function.Periodic f (y : ℤ)) :
    Function.Periodic f (Nat.gcd P (T.gcd id) : ℤ) := by
  induction T using Finset.induction_on with
  | empty => simpa using hP
  | insert a T ha ih =>
    have h := periodic_gcd (ih fun y hy => hT y (mem_insert_of_mem hy)) (hT a (mem_insert_self _ _))
    rwa [show Nat.gcd P ((insert a T).gcd id) = Nat.gcd (Nat.gcd P (T.gcd id)) a by
      rw [gcd_insert, id]
      change Nat.gcd P (Nat.gcd a (T.gcd id)) = _
      rw [Nat.gcd_comm a, Nat.gcd_assoc]]

variable {K : Type*} [Field K] [CharZero K]

/-- **The period `L` of `V_0`.**  Under the linked equations on the regular lists, `V_0` has period
`gcd (P, y : y ∈ T)` for any finite set `T` of sites `y` each carrying, through its mirror, a
multiplier of a score `a + j`, `j ≤ W`.  With the scores below `R` this is the paper's `L`. -/
theorem V0_period_gcd {a q P R W : ℕ} {H B l : ℤ} {A : ℕ → ℕ → K} {V : ℕ → ℤ → K}
    (h : LinkedLists a q P R W H B l A V) (T : Finset ℕ)
    (active : ∀ y ∈ T, ∃ j ≤ W, A j (a + j - y) ≠ 0) :
    Function.Periodic (tableExt V H P 0) (Nat.gcd P (T.gcd id) : ℤ) := by
  refine periodic_finset_gcd (tableExt_periodic V H P 0) T fun y hy => ?_
  obtain ⟨j, jW, mirror⟩ := active y hy
  exact linked_V0_period h j jW y mirror

end SkewExistenceAyb.Cutoffs
