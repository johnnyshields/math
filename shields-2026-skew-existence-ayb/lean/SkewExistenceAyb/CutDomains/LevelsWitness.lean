/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Levels
import SkewExistenceAyb.Boxes.CutWordInstance

/-!
# The hypotheses of the descent hold on coequal words

The pair of span `16` of `Boxes.cut_words_satisfiable_ne` satisfies `CutHeading` with `b = 3`,
`c = 1` and `B 0 ≠ 0`, the case using the recurrence at the start zero; its entries of the smallest
domain therefore translate by `3` at every reach below `3`.  The words have no wide item.
-/

namespace SkewExistenceAyb.CutDomains

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Boxes
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal

theorem cutHeading_satisfiable :
    ∃ (F G : Diagram) (h : Coequal F G 16)
      (hreach : ∀ i j, i + j + 0 < 16 → SkewExistenceAyb.ent h.xM i j = 0)
      (B : ZMod 3 → HField), B 0 ≠ 0 ∧ CutHeading h hreach 3 1 3 4 B ∧ Translates h 3 1 0 := by
  obtain ⟨F, G, h, hreach, B, B0, least, L, -, cutA, cutC⟩ := cut_words_satisfiable_ne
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
  exact ⟨F, G, h, hreach, B, B0, H, translates_zero H⟩

end SkewExistenceAyb.CutDomains
