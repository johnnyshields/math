/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricChart

/-!
# Adding the zero flag and one later flag never lowers the prefix height

`height X Y k = #{y ∈ Y | y ≤ k} − #{x ∈ X | x ≤ k}` with `X` the rows and `Y` the columns of a
board (weak feasibility is `0 ≤ height`).  Adding the smallest position `0` to the columns raises
the height by one at every `k ≥ 0`, and adding a row `t ≥ 0` lowers it by one for
`k ≥ t`.  Doing both never lowers the height anywhere, so a weakly feasible board stays weakly
feasible after the port operation of cases (b) and (d).
-/

namespace SkewRestorationBash

open SkewRibbonPeriod

theorem cells_card_filter_insert_le (S : Finset ℤ) (a k : ℤ) (ha : a ∉ S) :
    (((insert a S).filter (· ≤ k)).card : ℤ) = (S.filter (· ≤ k)).card + if a ≤ k then 1 else 0 := by
  rw [Finset.filter_insert]
  by_cases h : a ≤ k
  · rw [if_pos h, Finset.card_insert_of_notMem (by simp [ha]), if_pos h]
    push_cast; ring
  · rw [if_neg h, if_neg h]; simp

/-- Adding `0` to the second list and `t ≥ 0` to the first never lowers the height. -/
theorem height_insert_zero_le (X Y : Finset ℤ) (t : ℤ) (ht : 0 ≤ t) (h0 : (0 : ℤ) ∉ Y)
    (htX : t ∉ X) (k : ℤ) :
    height X Y k ≤ height (insert t X) (insert 0 Y) k := by
  unfold height
  rw [cells_card_filter_insert_le Y 0 k h0, cells_card_filter_insert_le X t k htX]
  by_cases hk : 0 ≤ k
  · by_cases htk : t ≤ k
    · simp [hk, htk]
    · simp [hk, htk]
  · have : ¬ t ≤ k := by omega
    simp [hk, this]

end SkewRestorationBash
