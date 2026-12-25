/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.SingularWindow

/-!
# A witness for the hypotheses of `singular_window`

`n = 1`, `u₀ = 0`, `r = 1`, `M = 2`, `B = 6`.  The carrier entries are `1` at the cost `0` and even
positions, the list of grade `1` alternates `1, -1` (period `2`, reflected about the box), and the
list of grade `0` is zero.  Every moving product vanishes, as the conclusion requires, while the
carrier and the opposite list are nonzero.
-/

namespace SkewExistenceAyb.CyclicPass

/-- The carrier entries: `1` at cost `0` on even positions. -/
def wx (u c : ℕ) : ℚ := if u = 0 ∧ c % 2 = 0 then 1 else 0

/-- The opposite lists: grade `1` alternates `1, -1`; grade `0` is zero. -/
def wW (z c : ℕ) : ℚ := if z = 1 then (if c % 2 = 0 then 1 else -1) else 0

theorem wW_reflect : Reflect wW 6 := by
  intro z c h
  have hz : z ≤ 6 := by omega
  have hc : c ≤ 6 := by omega
  unfold wW
  interval_cases z <;> interval_cases c <;> simp_all

theorem witness_window : ∀ a j, 1 ∣ a → a < 2 * 1 → 1 ∣ j → j < 2 * 1 →
    mv wx wW 1 0 a j = 0 := by
  refine singular_window (M := 2) (r := 1) wx wW (B := 6) (by norm_num) (one_dvd _) wW_reflect
    (fun u hu hun b => ?_) (fun b => ?_) (fun _ => True) ?_ (fun u hu => ?_) ?_
    (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (by norm_num)
  · have : u = 1 := by omega
    subst this
    simp [wW]
  · simp only [wW]
    rcases Nat.even_or_odd' b with ⟨t, rfl | rfl⟩ <;> simp [Nat.add_mod, Nat.mul_mod_right]
  · intro i j k _ _ _ h
    have hi : i ≤ 5 := by omega
    have hj : j ≤ 5 := by omega
    have hk : k = 5 - i - j := by omega
    subst hk
    interval_cases i <;> interval_cases j <;>
      simp [cycSum, triple, mv, wx, wW, Finset.sum_range_succ]
  · intro c b _ _
    exact absurd hu (by omega)
  · intro u hu hun a j _ ha _ hj
    interval_cases a <;> interval_cases j <;> interval_cases u <;>
      simp [mv, wx, wW]

end SkewExistenceAyb.CyclicPass
