/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The bounded pairs from the wedge (`a7bridge:bounded`)

The wedge (`a7bridge:wedge`) says that the specified mate returns to its prescribed fiber whenever
the exterior widths satisfy `a ≤ S` and `b ≤ S + a + 1`.  The corollary is the case in which both
widths are at most `S`.  The wedge itself is not formalized: it is the hypothesis `hwedge`, stated
for an arbitrary predicate `Returns i a b` (the return of the parameter `i` at the widths `a, b`),
and the cutoff `S i` may depend on the parameter, so the conclusion is uniform in all of them.

The arithmetic remark that follows the corollary is `wedge_period_bound`: for `a = k p`,
`b = m p` and `S = t p + w`, the condition `b ≤ S + a + 1` is `m ≤ t + k` when `w ≤ p - 2` and
`m ≤ t + k + 1` when `w = p - 1`.
-/

namespace SkewRestorationBash

/-- **The bounded pairs** (`a7bridge:bounded`), from the wedge as a hypothesis. -/
theorem bridge_bounded_of_wedge {ι : Type*} (S : ι → ℕ) (Returns : ι → ℕ → ℕ → Prop)
    (hwedge : ∀ i a b, a ≤ S i → b ≤ S i + a + 1 → Returns i a b) (i : ι) (α β : ℕ)
    (hα : α ≤ S i) (hβ : β ≤ S i) : Returns i α β :=
  hwedge i α β hα (by omega)

/-- The extra inclusive endpoint of the wedge adds a period exactly when `w = p - 1`. -/
theorem wedge_period_bound {p t k m w : ℕ} (hw : w < p) :
    m * p ≤ (t * p + w) + k * p + 1 ↔ (if w + 1 < p then m ≤ t + k else m ≤ t + k + 1) := by
  have hp : 0 < p := by omega
  constructor
  · intro h
    split_ifs with hlt
    · by_contra hc
      have : (t + k + 1) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
      nlinarith
    · by_contra hc
      have : (t + k + 2) * p ≤ m * p := Nat.mul_le_mul_right p (by omega)
      nlinarith
  · intro h
    split_ifs at h with hlt
    · have : m * p ≤ (t + k) * p := Nat.mul_le_mul_right p h
      nlinarith
    · have : m * p ≤ (t + k + 1) * p := Nat.mul_le_mul_right p h
      have hwp : w + 1 = p := by omega
      nlinarith

end SkewRestorationBash
