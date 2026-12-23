/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedHeights.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.TiedCuts
import SkewRestorationClock.Words.Basic

/-!
# The height at the end of the leading interval of a head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "In each source read the leading interval is stationary at sites
`1, …, M`."

The height of a pair of words is a prefix sum `H(k) = ∑_{i ≤ k} (Y_i - X_i)`
(`wordHeight_block`).  `tied_height_of_stationary`: if the words of the block `j` agree with those of
the block `0` at the phases `1, …, d`, the steps `Y - X` at `j p` vanish, and `H(j p - 1) = H(d) = 1`
(the cut before the block and the leading component `[0, d]` of the block `0` separated), then
`H(j p + d) = 1`: the leading component `[0, d]` of the block `j` is separated too.  With
`heightB B k = wordHeight (wordX B) (wordY B) k` this is the height hypothesis `htd` of
`tied_leading_cuts` for the head `t`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewRestorationClock.Words Finset

theorem wordHeight_block (X Y : ℕ → ℤ) (a d : ℕ) (ha : 1 ≤ a) :
    wordHeight X Y (a + d) = wordHeight X Y (a - 1) +
      ∑ r ∈ range (d + 1), (Y (a + r) - X (a + r)) := by
  unfold wordHeight
  have e1 : a - 1 + 1 = a := by omega
  have e2 : a + d + 1 = a + (d + 1) := by omega
  rw [e1, e2, Finset.sum_range_add]

theorem tied_height_of_stationary (X Y : ℕ → ℤ) (j p d : ℕ) (hj : 1 ≤ j * p)
    (hpre : wordHeight X Y (j * p - 1) = 1) (h0 : wordHeight X Y d = 1)
    (hY0 : Y 0 = 1) (hX0 : X 0 = 0)
    (hstat : ∀ r, 1 ≤ r → r ≤ d → X (j * p + r) = X r ∧ Y (j * p + r) = Y r)
    (hstep : Y (j * p) = X (j * p)) : wordHeight X Y (j * p + d) = 1 := by
  rw [wordHeight_block X Y (j * p) d hj, hpre]
  have hsum : ∑ r ∈ range (d + 1), (Y (j * p + r) - X (j * p + r)) =
      ∑ r ∈ range (d + 1), (Y r - X r) - (Y 0 - X 0) := by
    rw [eq_sub_iff_add_eq, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos d)),
      ← Finset.add_sum_erase _ (fun r => Y r - X r) (Finset.mem_range.mpr (Nat.succ_pos d))]
    simp only [Nat.add_zero, hstep, sub_self, zero_add]
    rw [add_comm (Y 0 - X 0)]
    congr 1
    exact Finset.sum_congr rfl fun r hr => by
      have hr' := Finset.mem_erase.mp hr
      have := Finset.mem_range.mp hr'.2
      rw [(hstat r (by omega) (by omega)).1, (hstat r (by omega) (by omega)).2]
  have hd : wordHeight X Y d = ∑ r ∈ range (d + 1), (Y r - X r) := rfl
  rw [hsum, ← hd, h0, hY0, hX0]
  norm_num

end SkewRestorationClock.Operators
