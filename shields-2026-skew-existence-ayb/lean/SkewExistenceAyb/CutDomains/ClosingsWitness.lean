/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Closings

/-!
# The free closings on coequal words

The pair of span `16` of `Boxes.cut_words_satisfiable_ne` satisfies `CutHeading` with `b = 3`,
`c = 1`; `LeafHeads` holds since `2 c ≤ b + 1`, and the column `4` is free.  So the closing of reach
`2` there is that of the column `1`.  The words have no wide item.
-/

namespace SkewExistenceAyb.CutDomains

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Boxes
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal

theorem cv_free_closing_satisfiable :
    ∃ (F G : Diagram) (h : Coequal F G 16), Free F 16 3 1 4 ∧ ClosedAt h 3 1 2 1 := by
  obtain ⟨F, G, h, hreach, B, -, least, L, -, cutA, cutC⟩ := cut_words_satisfiable_ne
  have H : CutHeading h hreach 3 1 3 4 B :=
    { facts := L
      cb := by omega
      long := by decide
      least := least
      bA := le_rfl
      AN := by omega
      bdA := dvd_rfl
      cutA := cutA
      bC := by omega
      CN := by omega
      bdC := by decide
      cutC := cutC }
  have free : Free F 16 3 1 4 := by
    intro a l pos _ long q
    have a1 := pos.one_le
    have := pos.above 4 (by omega) (by omega)
    change 1 < heightB F 4 at this
    omega
  exact ⟨F, G, h, free, cv_free_closing H (leafHeads_of_le (by omega)) 2 (by omega) (by omega)
    (by omega) 1 (by omega) free⟩

end SkewExistenceAyb.CutDomains
