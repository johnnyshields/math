/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.ActiveCorner

/-!
# The old values on a short matched item (`subsec:higher-small`)

The first step of the inheritance: on a matched item of width `W` with `W - c < p`,
`eq:active-interior` kills all the old values of the item.
-/

namespace SkewExistenceAyb.Coequal

open SkewGluing SkewRestorationClock.Words

variable {N m H A l p : ℕ} {F G D D' : Diagram}

/-- **The old values vanish** on a matched item `[A, A + l]` with `H < l < H + p`: the two ends
and the interior of length `l - H`, and the initial values it repeats. -/
theorem matched_old_zero {h : Coequal F G N} (M : Matched (D := D) (D' := D') h A l)
    (hN : N = m + H) (vX : VanishesBelow (ent h.xM) N m)
    (supp : ∀ i, diagList (ent h.xM) m i ≠ 0 → p ∣ i) (hl : H < l) (short : l - H < p) :
    diagList (ent h.xM) m A = 0 ∧ diagList (ent h.xM) m (A + (l - H)) = 0 ∧
      ∀ i, 0 < i → i < l - H →
        diagList (ent h.xM) m (A + i) = 0 ∧ diagList (ent h.xM) m i = 0 := by
  obtain ⟨ends, inner⟩ := active_interior M hN vX hl
  obtain ⟨z0, z1, z2⟩ := Induction.active_interior_zero (A := A) (L := l - H) supp
    (by omega) short ends inner
  exact ⟨z0, z1, fun i i0 il => ⟨z2 i i0 il, inner i i0 il ▸ z2 i i0 il⟩⟩

end SkewExistenceAyb.Coequal
