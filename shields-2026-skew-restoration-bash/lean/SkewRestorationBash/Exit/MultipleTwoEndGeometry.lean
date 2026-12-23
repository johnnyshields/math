/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The geometry of two remaining end heads in a single maximal class

With one maximal class of span `S = tp + w`, the true end distances `b_-`, `b_+` to the first and
last selected occurrences are multiples of `p` exceeding `S`, hence at least `(t+1)p`, and the span
from the first selected least column to the last selected terminal row is at least `S`.  The span of
the mate is `N = M p + w`.  This gives the inequalities that place the two blind heads at the
distinct, nonadjacent grids `t` and `M - t`, separated by a complete maximal child.
-/

namespace SkewRestorationBash

/-- A multiple of `p` exceeding `t p + w` with `w < p` is at least `(t + 1) p`. -/
theorem multiple_gt_ge {p w t b : ℕ} (hw : w < p) (hb : p ∣ b) (hS : t * p + w < b) :
    (t + 1) * p ≤ b := by
  obtain ⟨k, rfl⟩ := hb
  by_contra h
  have hk : k ≤ t := by
    by_contra hk
    exact h (by nlinarith)
  nlinarith

/-- **Two aligned end heads: the span inequalities.** -/
theorem two_end_span_bounds {p w t M N bm bq mid : ℕ} (hw : w < p) (hp : 0 < p)
    (hbm : p ∣ bm) (hbq : p ∣ bq) (hSm : t * p + w < bm) (hSq : t * p + w < bq)
    (hmid : t * p + w ≤ mid) (hN : N = bm + mid + bq) (hNM : N = M * p + w) :
    (3 * t + 2) * p + w ≤ N ∧ 3 * t + 2 ≤ M ∧ t + 2 ≤ M - t - t := by
  have h1 := multiple_gt_ge hw hbm hSm
  have h2 := multiple_gt_ge hw hbq hSq
  have hN' : (3 * t + 2) * p + w ≤ N := by nlinarith
  refine ⟨hN', ?_, ?_⟩
  · by_contra h
    have : M * p + w < (3 * t + 2) * p + w := by
      have : M < 3 * t + 2 := by omega
      nlinarith
    omega
  · have : 3 * t + 2 ≤ M := by
      by_contra h
      have : M * p + w < (3 * t + 2) * p + w := by
        have : M < 3 * t + 2 := by omega
        nlinarith
      omega
    omega

end SkewRestorationBash
