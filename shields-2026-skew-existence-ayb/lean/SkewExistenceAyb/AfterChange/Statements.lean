/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.Ring.Int.Defs

/-!
# The conclusions of the measurement on the new component

The conclusions of `subsec:after-change` on the lists `z^u_i = X'_{N-i,i-δ+u}` and
`y^v_j = Y'_{N-j,j+v}`, as predicates.  **Neither is proved in this library.**  The physical
assertions of that subsection (the trivial substitution and the vanishing whole rows) are not
part of these predicates.
-/

namespace SkewExistenceAyb.AfterChange

variable {K : Type*} [Zero K]

/-- At positive reach: the leading profile off `l` has period `l` on the fitting positions, and
every positive list `y^v`, `v < l`, has this period everywhere it fits. -/
def PositivePeriod (N : ℤ) (l : ℕ) (y : ℕ → ℤ → K) : Prop :=
  ∀ v : ℕ, v < l → ∀ j : ℤ, (v = 0 → ¬(l : ℤ) ∣ j) → 0 ≤ j → j + l ≤ N - v →
    y v (j + l) = y v j

/-- At zero reach, for `0 < r < a`: an unexcluded pair of `X'` with neither actual exponent `a`
lies on the `d`-grid in both indices; `y^r` has period `a` on the positions off `d` in both
indices, and on all positions when `d ∤ r`. -/
def ZeroReachGrid (N a d : ℤ) (Excluded : ℤ → Prop) (z y : ℕ → ℤ → K) : Prop :=
  ∀ r : ℕ, 0 < r → (r : ℤ) < a →
    (∀ i, z r i ≠ 0 → ¬Excluded i → ¬Excluded (N - r - i) → N - i ≠ a → i + r ≠ a →
      d ∣ i ∧ d ∣ i + r) ∧
    (∀ j, ¬d ∣ j → ¬d ∣ j + r → 0 ≤ j → j + a ≤ N - r → y r (j + a) = y r j) ∧
    (¬d ∣ (r : ℤ) → ∀ j, 0 ≤ j → j + a ≤ N - r → y r (j + a) = y r j)

end SkewExistenceAyb.AfterChange
