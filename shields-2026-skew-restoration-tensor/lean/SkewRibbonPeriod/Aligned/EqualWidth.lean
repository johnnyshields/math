-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/EqualWidth.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonPeriod/Aligned/EqualWidth.lean
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/EqualWidth.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/EqualWidth.lean (spanning ribbon head inclusions)
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Ring.Nat

/-!
# Equal span law forces equal overlap widths

Formalizes `shields-2026-skew-ribbon-period.tex`, "Completion of period rigidity" (`sec:fold`,
`cor:equal-width-ribbon`), the arithmetic part: two proper charts of one common span and common
period `p` have equal overlap widths and equal outer spans, because `N = p M + w = p M' + u` with
`0 ≤ w, u < p`.

The remaining assertion of `cor:equal-width-ribbon`, that the second outer is a ribbon, needs
corner transport and is not in this module.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- `N = p M + w = p M' + u` with `w, u < p` gives `w = u` and `M = M'`. -/
theorem equal_width_of_span_law {p M M' w u : ℕ} (hw : w < p) (hu : u < p)
    (h : p * M + w = p * M' + u) : w = u ∧ M = M' := by
  have hp : 0 < p := by omega
  have e1 : (p * M + w) / p = M := by
    rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hw]; simp
  have e2 : (p * M' + u) / p = M' := by
    rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hu]; simp
  have e3 : (p * M + w) % p = w := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
  have e4 : (p * M' + u) % p = u := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
  refine ⟨?_, ?_⟩
  · rw [← e3, ← e4, h]
  · rw [← e1, ← e2, h]

end SkewRibbonPeriod
