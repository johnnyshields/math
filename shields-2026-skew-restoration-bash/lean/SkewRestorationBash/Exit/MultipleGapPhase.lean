/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Group.Int

/-!
# A gap position is not a deleted flag

The two flags a link deletes sit at the phases fixed by the selected component: the deleted row is
`w` past a multiple of `p` and the deleted column is a multiple of `p`.  A gap position
`j p + (w + 1) + i`, `i ≤ d` with `w + 1 + (d + 1) = p`, has residue strictly between `w`
and `p`, so
it is neither.
-/

namespace SkewRestorationBash

/-- The residue of a gap position is `w + 1 + i`. -/
theorem gap_position_emod {p w d j : ℕ} (hdp : w + 1 + (d + 1) = p) (i : Fin (d + 1)) :
    ((j * p + (w + 1) + i.val : ℕ) : ℤ) % (p : ℤ) = ((w + 1 + i.val : ℕ) : ℤ) := by
  have hi := i.isLt
  have hp : (0 : ℤ) < p := by exact_mod_cast (by omega : 0 < p)
  have h1 : ((j * p + (w + 1) + i.val : ℕ) : ℤ) = ((w + 1 + i.val : ℕ) : ℤ) + (j : ℤ) * p := by
    push_cast; ring
  rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by positivity)]
  exact_mod_cast (by omega : w + 1 + i.val < p)

/-- A gap position is not a row at phase `w`. -/
theorem gap_position_ne_row {p w d j : ℕ} (hdp : w + 1 + (d + 1) = p) {x : ℤ}
    (hx : x % (p : ℤ) = (w : ℤ)) (i : Fin (d + 1)) :
    ((j * p + (w + 1) + i.val : ℕ) : ℤ) ≠ x := by
  intro h
  have h2 := gap_position_emod (j := j) hdp i
  rw [h, hx] at h2
  have : (w : ℤ) = ((w + 1 + i.val : ℕ) : ℤ) := h2
  omega

/-- A gap position is not a column at phase `0`. -/
theorem gap_position_ne_col {p w d j : ℕ} (hdp : w + 1 + (d + 1) = p) {x : ℤ}
    (hx : x % (p : ℤ) = 0) (i : Fin (d + 1)) :
    ((j * p + (w + 1) + i.val : ℕ) : ℤ) ≠ x := by
  intro h
  have h2 := gap_position_emod (j := j) hdp i
  rw [h, hx] at h2
  have : (0 : ℤ) = ((w + 1 + i.val : ℕ) : ℤ) := h2
  omega

end SkewRestorationBash
