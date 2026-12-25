/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# The bound on the direct lag, and the lift of outer phases

Formalizes `shields-2026-skew-existence-ayb.tex`, `eq:max-size` in the proof of `lem:maximal`,
and the phase bound used to lift a common template from the outers.
-/

namespace SkewExistenceAyb.EquationsEarly

/-- **`eq:max-size`.**  Let the direct lag be `τ = t f` on a pair of span `M f + w`, where the
outers of span `M` have lag `t` satisfying `eq:half`.  Then `2τ + f ≤ M f`. -/
theorem max_size {M f t : ℕ} (half : 2 * t < M) : 2 * (t * f) + f ≤ M * f := by
  calc 2 * (t * f) + f = (2 * t + 1) * f := by ring
    _ ≤ M * f := Nat.mul_le_mul_right f half

/-- A varying outer slot of phase `j ≤ M mod k` on the stream at phase `x ≤ w < f` lifts to a
phase at most `l mod (k f)`, where `l = M f + w`. -/
theorem lift_phase_le {M f w k j x : ℕ} (hk : 0 < k) (hw : w < f) (hj : j ≤ M % k)
    (hx : x ≤ w) : j * f + x ≤ (M * f + w) % (k * f) := by
  have hlt : M % k * f + w < k * f := by
    have h1 : (M % k + 1) * f ≤ k * f := Nat.mul_le_mul_right f (Nat.mod_lt M hk)
    rw [Nat.add_mul, one_mul] at h1
    omega
  have e : M * f + w = (M % k * f + w) + M / k * (k * f) := by
    conv_lhs => rw [← Nat.mod_add_div M k]
    ring
  rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
  exact Nat.add_le_add (Nat.mul_le_mul_right f hj) hx

end SkewExistenceAyb.EquationsEarly
