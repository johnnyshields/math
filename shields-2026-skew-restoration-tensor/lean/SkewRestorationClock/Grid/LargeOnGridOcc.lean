/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LargeOnGridOcc.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinPhase
import SkewRestorationClock.Grid.LargeExtremesReduction

/-!
# `LargeOnGrid` from the opening of the occurrences on the grid

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first clause): "All large intervals on `H` open on the pitch grid and close at
phase `w`", together with "all remaining factors have span below `p`".

For a `Windows.Setting` the occurrences are the positive components `[O₂.a (i+1), O₂.e i]` of the
flags of the mate, of span `s = t p + w`, opening on the grid (`Setting.opens_on_grid`).
`LargeAreOccurrences S` says that every positive component of the mate flags of span at least `p`
is an occurrence.  This is not part of the `Setting` (nothing there excludes a further positive
component of span at least `p`), and it is necessary for `LargeOnGrid`: a long component that is
not an occurrence need not open on the grid.  `largeOnGrid_of_occurrences`:
`LargeAreOccurrences` and `w ≤ s` give `LargeOnGrid` (`Setting.matchingC` is a theorem).
`reflect_grid`: the reflection of a grid interval `[a p, (a + l) p + w]` in a profile of span
`M p + w` is the grid interval `[(M - a - l) p, (M - a) p + w]` of the same shape.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- Every positive component of the flags of the mate of span at least `p` is an occurrence. -/
def LargeAreOccurrences (S : Setting p w s f P₁ P₂) : Prop :=
  ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A →
    ∃ i, i < S.O₂.r ∧ A = S.O₂.a (i + 1) ∧ B = S.O₂.e i

/-- **`LargeOnGrid` of the mate**, from the matching of the borders and the fact that the large
positive components are the occurrences. -/
theorem largeOnGrid_of_occurrences (S : Setting p w s f P₁ P₂)
    (hws : w ≤ s) (hocc : LargeAreOccurrences S) : LargeOnGrid P₂ p w := by
  have hmatch := S.matchingC
  intro A B hAB hspan
  obtain ⟨i, hi, rfl, rfl⟩ := hocc A B hAB hspan
  obtain ⟨j, hj⟩ := S.opens_on_grid hmatch (k := i + 1) (by omega)
  obtain ⟨t, ht⟩ := S.span_phase hws
  refine ⟨j, t, hj, ?_⟩
  rw [S.O₂.e_eq i hi, hj, ht]
  ring

/-- The reflection of a grid interval in a profile of span `M p + w`. -/
theorem reflect_grid {M a l : ℕ} (hal : a + l ≤ M) :
    (M * p + w) - ((a + l) * p + w) = (M - a - l) * p ∧
      (M * p + w) - (a * p) = ((M - a - l) + l) * p + w := by
  obtain ⟨c, rfl⟩ : ∃ c, M = a + l + c := ⟨M - (a + l), by omega⟩
  have h1 : a + l + c - a - l = c := by omega
  rw [h1]
  constructor
  · have : (a + l + c) * p + w - ((a + l) * p + w) = c * p := by
      rw [Nat.add_mul (a + l) c p]; omega
    exact this
  · have : (a + l + c) * p + w - a * p = (c + l) * p + w := by
      have e : (a + l + c) * p = a * p + (c + l) * p := by ring
      rw [e]; omega
    exact this

end SkewRestorationClock.Grid
