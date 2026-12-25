/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Growth

/-!
# `subsec:lag-row`: the stop at a divisor of the pitch

The two arithmetic ends of the branch `f ≤ κ`.  A leading cycle of least period `d` which
translates by `f` at the classes `0 < x < d` has `d ∣ f`, one increment being restored by
summation.  Once the profiles of grade below `f` have period `f`, the restricted growth stops at
a divisor of `f`.  The translation of the raw derivatives which gives these periods is not proved
here.
-/

namespace SkewExistenceAyb.History

open Finset

/-- **`d ∣ f` from the leading cycle.** -/
theorem dvd_pitch_of_leading {M : Type*} [AddCommGroup M] {d f : ℕ} [NeZero d]
    (c : ZMod d → M) (least : ∀ u : ℕ, Function.Periodic c (u : ZMod d) → d ∣ u)
    (translate : ∀ x : ZMod d, x ≠ 0 → c (x + f) = c x) : d ∣ f := by
  have zero : c (0 + f) = c 0 := by
    have total : ∑ x, (c (x + f) - c x) = 0 := by
      rw [sum_sub_distrib, sub_eq_zero]
      exact Fintype.sum_equiv (Equiv.addRight (f : ZMod d)) _ _ fun _ => rfl
    rw [sum_eq_single 0 (fun x _ x0 => sub_eq_zero.2 (translate x x0))
      (fun h => absurd (mem_univ _) h)] at total
    exact sub_eq_zero.1 total
  refine least f fun x => ?_
  rcases eq_or_ne x 0 with rfl | x0
  · exact zero
  · exact translate x x0

/-- **The stop at a divisor of the pitch.**  `b` is the stopped step of the growth from `d`; if
the pitch `f`, a multiple of `d`, is stable, then `b ∣ f`. -/
theorem stopped_step_dvd_pitch {V : Type*} {Y : ℕ → ℤ → V} {n : ℤ} {d p f : ℕ} (d0 : 0 < d)
    (p0 : 0 < p) (dp : d ∣ p) (period : ∀ v x, Y v (x + p) = Y v x) (f0 : 0 < f) (df : d ∣ f)
    (stable : Stable Y n f) :
    ∃ b, 0 < b ∧ d ∣ b ∧ b ∣ f ∧ Stable Y n b ∧
      ∀ q, 0 < q → d ∣ q → Closed Y n q → b ∣ q := by
  obtain ⟨b, b0, db, sb, least⟩ := exists_stopped_step (n := n) d0 p0 dp period
  exact ⟨b, b0, db, least f f0 df (stable.closed f0), sb, least⟩

end SkewExistenceAyb.History
