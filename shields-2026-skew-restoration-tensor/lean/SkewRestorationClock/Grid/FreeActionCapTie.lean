/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCapTie.lean (dependency closure of the cell admission)
import SkewRestorationClock.Ribbon.CapTable

/-!
# The cap table of the end heads of a profile

`CapTie P p w M cs s t R C` records that `(cs, s, t, R, C)` is a base of the cap table (`eq:cap-table`)
whose initial and terminal lists are the head lists of the closed words of `P` at the blocks `0` and
`M`, with the slot positions and the lists inside `[0, w]`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon

/-- A cap table whose caps are the end heads of the closed words of `P`. -/
def CapTie {n : ℕ} (P : Profile n) (p w M : ℕ) (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ) :
    Prop :=
  IsBase cs s t R C ∧
    headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1 ∧
    headLists (wordX P.cells) (wordY P.cells) p w M = slotHead cs s t R C 1 0 ∧
    s < w + 1 ∧ t < w + 1 ∧ (∀ r ∈ R, r < w + 1) ∧ (∀ c ∈ C, c < w + 1)

end SkewRestorationClock.Grid
