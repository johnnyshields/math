/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Chain
import SkewExistenceAyb.Prefix.Witness

/-!
# The chain of periods on two named words

The coequal pair `δ₆/(2,1,1,1)`, `(6,6,6,6,5,2)/δ₅` of span `11` has reach `0` and the leading
list `±1` of period `2`.  On it the lists of `Forces.Chain` with `U = 2` are periodic at grade
`0`, and the chain starts `1, 2`.

* `witness_chain`: `m_0 = 1`, `m_1 = 2`, and the periodicity hypothesis of `width_lt_of_chain`
  at `r = 0`.

The width bound then applies to positive items of the first word with odd opening.  This pair
has none (its one positive item opens at `4`), so the instance does not exercise the conclusion.
-/

namespace SkewExistenceAyb.Forces

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.AlignmentWitness

/-- **The chain on the named pair** is `1, 2, …`, with periodic diagonals. -/
theorem witness_chain :
    chain (lists coequal 2) (fun _ _ => ∅) 0 = 1
      ∧ chain (lists coequal 2) (fun _ _ => ∅) 1 = 2
      ∧ ∀ u < chain (lists coequal 2) (fun _ _ => ∅) 0, ∀ t, 0 < t → t + 2 + u < 11 →
          coequal.rx (t + 2 + u) (t + 2) = coequal.rx (t + u) t := by
  have L := leadingCycle
  have diag : ∀ i, 1 ≤ i → i < 11 → coequal.rx i i = B i := fun i h1 h2 =>
    L.values i h1 h2 (by omega)
  refine ⟨rfl, ?_, fun u hu t t0 tl => ?_⟩
  · change step (lists coequal 2) (fun _ _ => ∅) 1 = 2
    have dvd : step (lists coequal 2) (fun _ _ => ∅) 1 ∣ 2 := by
      refine step_dvd_of_preserves _ _ Nat.one_pos (fun _ _ _ _ => Iff.rfl) (one_dvd _)
        fun u _ y _ => ?_
      rw [show ((2 : ℕ) : ZMod 2) = 0 from ZMod.natCast_self 2, add_zero]
    have ne : step (lists coequal 2) (fun _ _ => ∅) 1 ≠ 1 := by
      intro c
      have p := step_preserves (lists coequal 2) (fun _ _ => ∅) Nat.one_pos 0 (by omega) 1
        (Set.notMem_empty _)
      rw [c, Nat.cast_one] at p
      have v1 : lists coequal 2 0 1 = B 1 := by
        have e : (((1 : ZMod 2) - 1).val + 1) = 1 := by decide
        unfold lists
        rw [e, diag 1 le_rfl (by omega), Nat.cast_one]
      have v0 : lists coequal 2 0 (1 + 1) = B 0 := by
        have e : ((((1 : ZMod 2) + 1) - 1).val + 1) = 2 := by decide
        have two : ((2 : ℕ) : ZMod 2) = 0 := ZMod.natCast_self 2
        unfold lists
        rw [e, diag 2 (by omega) (by omega), two]
      rw [v0, v1] at p
      unfold B at p
      rw [ite_eq_left rfl, ite_eq_right one_ne_zero] at p
      have : (2 : HField) = 0 := by linear_combination -p
      exact two_ne_zero this
    rcases (Nat.dvd_prime Nat.prime_two).1 dvd with h | h
    · exact absurd h ne
    · exact h
  · have u0 : u = 0 := by
      change u < 1 at hu
      omega
    subst u
    rw [add_zero, add_zero, diag t t0 (by omega), diag (t + 2) (by omega) (by omega)]
    congr 1
    rw [Nat.cast_add, show ((2 : ℕ) : ZMod 2) = 0 from ZMod.natCast_self 2, add_zero]

end SkewExistenceAyb.Forces
