/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.DescLoad.TurnItem

/-!
# The two shifts of `Y` from one period

In `eq:last-cutoff` the shift by `z = R + n` and the shift by `N - z - R` are both instances of the
period `z` of `Y`, the second because `N - z - R` is a multiple of `z`.
-/

namespace SkewExistenceAyb.DescLoad

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.ForceInputs

variable {F B : Diagram} {N : ℕ}

/-- **The covering sum of `eq:last-cutoff` from the period `z = R + n` of `Y`**, for
`N - z - R = q z`.  The period is asked on the rows `m ≤ l` for one step, and on the row `R + l`
for `q` steps. -/
theorem covering_sum_of_period (h : Coequal F B N) (unit : wS h.left = wS h.right)
    {e R n u₀ l t q : ℕ} (small : u₀ + l + e < n) (et : e < t)
    (span : N = R + n + R + q * (R + n))
    (reach : ∀ i k, i + e < k → pairY h.left h.right h.span_left h.span_right i k = 0)
    (cut : IsCut F (R + n - 1))
    (first : ∀ m, 1 ≤ m → m ≤ l → t ≤ m + e →
      pairY h.left h.right h.span_left h.span_right (m + (R + n)) (t + (R + n))
        = pairY h.left h.right h.span_left h.span_right m t)
    (row : ∀ j < q, ∀ k, R + t < k → k ≤ R + l + e →
      pairY h.left h.right h.span_left h.span_right (R + l + (j + 1) * (R + n))
          (k + (j + 1) * (R + n))
        = pairY h.left h.right h.span_left h.span_right (R + l + j * (R + n))
          (k + j * (R + n))) :
    phi (kernelEntry h.left h.span_left) (pairY h.left h.right h.span_left h.span_right)
      R n e t l u₀ = 0 := by
  refine covering_sum_of_shift h unit small et (by omega) reach cut
    (fun m m1 ml tm => ?_) fun k k1 k2 => ?_
  · rw [Nat.add_comm (R + n) m, Nat.add_comm (R + n) t]
    exact first m m1 ml tm
  have iterate : ∀ j ≤ q, pairY h.left h.right h.span_left h.span_right
      (R + l + j * (R + n)) (k + j * (R + n))
        = pairY h.left h.right h.span_left h.span_right (R + l) k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      rw [row j (by omega) k k1 k2, ih (by omega)]
  have shift : N - (R + n) = R + q * (R + n) := by omega
  rw [show N - (R + n) + l = R + l + q * (R + n) by omega,
    show N - (R + n) + (k - R) = k + q * (R + n) by omega]
  exact iterate q le_rfl


end SkewExistenceAyb.DescLoad
