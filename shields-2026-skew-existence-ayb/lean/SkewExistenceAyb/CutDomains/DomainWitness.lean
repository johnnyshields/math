/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.DomainCuts
import SkewExistenceAyb.Boxes.CutWordInstance

/-!
# The closings in a domain on coequal words

The pair of span `16` of `Boxes.cut_words_satisfiable_ne`, taken as its own domain, has the free
column `4` with `b = 3`, `c = 1`; there the closing of reach `2` and the diagonal closing hold.
The words have no wide item.
-/

namespace SkewExistenceAyb.CutDomains

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Boxes
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal

theorem domain_closings_satisfiable :
    ∃ (F G : Diagram) (h : Coequal F G 16)
      (hreach : ∀ i j, i + j + 0 < 16 → SkewExistenceAyb.ent h.xM i j = 0),
      ClosedAt h 3 1 2 1 ∧
        (h.board 0 hreach).ent (4 : ℕ) (4 : ℕ) = (h.board 0 hreach).ent (1 : ℕ) (1 : ℕ) := by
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
  have root := Sub.root (hreach := hreach) L H.two
  refine ⟨F, G, h, hreach, ?_, ?_⟩
  · exact dcv_free_closing H root 2 (by omega) (by omega) (by omega) 1 (by omega) free
  · exact dclosing_diag H root DiagChain.root (by omega) (i := 1) (by omega) free

end SkewExistenceAyb.CutDomains
