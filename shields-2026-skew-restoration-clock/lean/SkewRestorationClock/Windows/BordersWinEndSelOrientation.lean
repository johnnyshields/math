/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinOrientation
import SkewRestorationClock.Windows.BordersWinMateEnds

/-!
# The end selections of the mate from the orientation of the inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the first and last `p`-diagonal windows of the mate agree with those of the source.

`endSel_of_orientation`: under `OrientationAgree p PF PH`, `w < p` and `w` below both spans, the
end selections of the proper board of `PH` are those of `PF` (`EndSelAgree PH PF w`) or those of
the half-turn of `PF` (`EndSelAgree PH PF.rotate w`): the selections at the positions `1, …, w`
of the proper board and, through the rotated fields, at the positions `span - w, …, span - 1`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Domino SkewRestorationClock.Strip

variable {n n' : ℕ}

/-- **`EndSelAgree` against the half-turn**: moving the half-turn from one profile to the other. -/
theorem EndSelAgree.rotate_swap {A : Profile n} {B : Profile n'} {w : ℕ}
    (h : EndSelAgree A.rotate B w) : EndSelAgree A B.rotate w where
  col k h1 h2 := by
    have := h.colR k h1 h2
    rw [Profile.rotate_rotate] at this
    exact this
  row k h1 h2 := by
    have := h.rowR k h1 h2
    rw [Profile.rotate_rotate] at this
    exact this
  colR k h1 h2 := by
    have := h.col k h1 h2
    rw [Profile.rotate_rotate]
    exact this
  rowR k h1 h2 := by
    have := h.row k h1 h2
    rw [Profile.rotate_rotate]
    exact this

/-- **The end selections of the mate from `OrientationAgree`.** -/
theorem endSel_of_orientation {PF : Profile n} {PH : Profile n'} {p w : ℕ}
    (h : OrientationAgree p PF PH) (hwp : w < p) (hwF : w < Prof.span PF)
    (hwH : w < Prof.span PH) :
    EndSelAgree PH PF w ∨ EndSelAgree PH PF.rotate w := by
  rcases h with h | h
  · exact Or.inl (endSelAgree_of_uAgree hwp hwF hwH h).symm
  · right
    have h1 : EndSelAgree PF PH.rotate w :=
      endSelAgree_of_uAgree hwp hwF (by rw [span_rotate_eq]; exact hwH) h
    exact EndSelAgree.rotate_swap h1.symm

end SkewRestorationClock.Windows
