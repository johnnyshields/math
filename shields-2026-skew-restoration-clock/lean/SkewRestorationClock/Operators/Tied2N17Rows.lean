/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.N17Unique

/-!
# The first rows of the two source window heads of the `N = 17` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): the arguments `hrS`, `hrT` of `Cell.n17_incl_unique`, the vanishing above
`d = 1` of the first row of the plain and of the turned source head of `n17Mate` at the window `s = 3`.
The only entry above `d` of a window of width `2` is the corner `(0, 2)`, which vanishes in both readings
(`n17Mate_corner_zero`, `n17Mate_corner_zero_turn`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem n17_hrS {eF : n17C ≃ n17I}
    (heF : ∀ c d : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((eF c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((eF d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hwF : ∀ c : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span n17Mate + 1)) : ℕ)) :
    ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow heF hwF (Prof.isPaddedInverse_properPaddedInverse n17Mate) n17_hws
        n17Mate_cuts.1 n17Mate_cuts.2.1).L 0 y = 0 := by
  intro y hy
  have : y = Fin.last 2 := Fin.ext (by have := y.2; simp; omega)
  subst this
  exact n17Mate_corner_zero

theorem n17_hrT {eF : n17C ≃ n17I}
    (heF : ∀ c d : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) < (d : Fin (Prof.span n17Mate + 1)) →
      ((eF c : Fin (Prof.span n17Mate + 1)) : ℕ) < ((eF d : Fin (Prof.span n17Mate + 1)) : ℕ))
    (hwF : ∀ c : n17C, ((c : Fin (Prof.span n17Mate + 1)) : ℕ) ≤
      ((eF c : Fin (Prof.span n17Mate + 1)) : ℕ)) :
    ∀ y : Fin (2 + 1), 1 < (y : ℕ) →
      (HeadBoard.ofWindow (turnPair_mono eF heF) (turnPair_weak eF hwF)
        (board_antiT (Prof.isPaddedInverse_properPaddedInverse n17Mate)
          (Prof.properPadded_zero_notMem n17Mate) (Prof.properPadded_last_notMem n17Mate)).1
        n17_hws n17Mate_cuts.2.2.2.1 n17Mate_cuts.2.2.2.2).L 0 y = 0 := by
  intro y hy
  have : y = Fin.last 2 := Fin.ext (by have := y.2; simp; omega)
  subst this
  exact n17Mate_corner_zero_turn

end SkewRestorationClock.Cell
