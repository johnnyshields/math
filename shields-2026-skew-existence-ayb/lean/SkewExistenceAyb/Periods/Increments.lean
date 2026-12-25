/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# Restoring a missing increment on a cycle

The increments of a list along an orbit of a translation sum to zero.  A translation which is
known to preserve a list at all but one point of each orbit preserves it everywhere, and if it
is known at all but two points, the two remaining increments are opposite.
-/

namespace SkewExistenceAyb

open Finset

variable {G V : Type*} [AddCommGroup G] [Finite G] [AddCommGroup V]

omit [Finite G] in
/-- The increments by `a` along the orbit of `x` sum to zero. -/
theorem sum_increments_eq_zero (B : G → V) (a x : G) :
    ∑ k ∈ range (addOrderOf a), (B (x + k • a + a) - B (x + k • a)) = 0 := by
  have h : ∀ k : ℕ, B (x + k • a + a) - B (x + k • a)
      = (fun m : ℕ => B (x + m • a)) (k + 1) - (fun m : ℕ => B (x + m • a)) k := by
    intro k
    simp only [succ_nsmul, add_assoc]
  simp_rw [h]
  rw [sum_range_sub (fun m : ℕ => B (x + m • a))]
  simp [addOrderOf_nsmul_eq_zero]

/-- The only missing increment on an orbit is zero. -/
theorem increment_eq_zero_of_others {B : G → V} {a x : G}
    (h : ∀ k < addOrderOf a, k • a ≠ 0 → B (x + k • a + a) = B (x + k • a)) :
    B (x + a) = B x := by
  have hs := sum_increments_eq_zero B a x
  rw [sum_eq_single 0] at hs
  · simpa [sub_eq_zero] using hs
  · intro k hk hk0
    rw [sub_eq_zero]
    exact h k (mem_range.1 hk) (nsmul_ne_zero_of_lt_addOrderOf hk0 (mem_range.1 hk))
  · intro h0
    exact absurd (mem_range.2 (addOrderOf_pos a)) h0

/-- Two missing increments which are equal both vanish, if `V` has no `2`-torsion; this covers
the case where the two missing points lie on different orbits, or coincide. -/
theorem forall_increment_eq_zero {B : G → V} {a u v : G}
    (htwo : ∀ w : V, w + w = 0 → w = 0)
    (hoff : ∀ x, x ≠ u → x ≠ v → B (x + a) = B x)
    (huv : B (u + a) - B u = B (v + a) - B v) :
    ∀ x, B (x + a) = B x := by
  have hu : B (u + a) = B u := by
    by_cases hv : ∃ m < addOrderOf a, v = u + m • a ∧ m ≠ 0
    · obtain ⟨m, hm, hvm, hm0⟩ := hv
      have hs := sum_increments_eq_zero B a u
      rw [sum_eq_add_of_mem 0 m (mem_range.2 (addOrderOf_pos a)) (mem_range.2 hm)
        (Ne.symm hm0)] at hs
      · rw [zero_nsmul, add_zero, ← hvm, ← huv] at hs
        exact sub_eq_zero.1 (htwo _ hs)
      · intro k hk hk'
        rw [sub_eq_zero]
        refine hoff _ ?_ ?_
        · intro e
          exact nsmul_ne_zero_of_lt_addOrderOf hk'.1 (mem_range.1 hk) (by simpa using e)
        · intro e
          rw [hvm] at e
          exact hk'.2 (nsmul_injOn_Iio_addOrderOf (mem_range.1 hk) hm (add_left_cancel e))
    · refine increment_eq_zero_of_others fun k hk hk0 => hoff _ (by simpa using hk0) ?_
      intro e
      exact hv ⟨k, hk, e.symm, fun h => hk0 (by simp [h])⟩
  intro x
  by_cases hxu : x = u
  · rw [hxu, hu]
  by_cases hxv : x = v
  · rw [hxv, ← sub_eq_zero, ← huv, hu, sub_self]
  exact hoff x hxu hxv

end SkewExistenceAyb
