/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.Diagonal
import SkewExistenceAyb.Boxes.CutWordInstance

/-!
# The diagonal statement on coequal words

The pair of span `12` of `Boxes.cut_words_satisfiable` satisfies `CutHeading` with `b = 3` and
`c = 0`, and its cycle is nonzero at the class `1`.  So the diagonal entries at the positions `1`
and `10`, near the two ends, agree.  The words have no wide item.
-/

namespace SkewExistenceAyb.CutDomains

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Boxes
  SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal

theorem cut_diagonal_satisfiable :
    ∃ (F G : Diagram) (h : Coequal F G 12)
      (hreach : ∀ i j, i + j + 0 < 12 → SkewExistenceAyb.ent h.xM i j = 0)
      (B : ZMod 3 → HField), B 1 ≠ 0 ∧ CutHeading h hreach 3 0 3 3 B ∧
        (h.board 0 hreach).ent (1 : ℕ) (1 : ℕ) = (h.board 0 hreach).ent (10 : ℕ) (10 : ℕ) := by
  obtain ⟨F, G, h, hreach, B, B0, least, L, -, cutA, cutC⟩ := cut_words_satisfiable
  have H : CutHeading h hreach 3 0 3 3 B :=
    { facts := L
      cb := by omega
      long := by decide
      least := least
      bA := le_rfl
      AN := by omega
      bdA := dvd_rfl
      cutA := cutA
      bC := le_rfl
      CN := by omega
      bdC := by decide
      cutC := cutC }
  have odd : ∀ i, B (-i) = -B i := fun i => by
    have o := L.odd i
    rwa [Nat.cast_zero, zero_sub] at o
  have B00 : B 0 = 0 := by
    have o := odd 0
    rw [neg_zero] at o
    have : (2 : HField) * B 0 = 0 := by linear_combination o
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have B1 : B 1 ≠ 0 := by
    intro z
    refine B0 (funext fun i => ?_)
    have cases : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = -1 := by decide
    rcases cases i with e | e | e
    · rw [e, B00, Pi.zero_apply]
    · rw [e, z, Pi.zero_apply]
    · rw [e, odd, z, neg_zero, Pi.zero_apply]
  have root := Sub.root (hreach := hreach) L H.two
  have e1 : ((1 : ℕ) : ZMod 3) = 1 := Nat.cast_one
  refine ⟨F, G, h, hreach, B, B1, H, ?_⟩
  exact sub_diag (x₁ := 1) (x₂ := 10) H root root (by decide) (by decide) (by decide)
    (by rwa [e1]) (by omega) (by omega) (outer_opening H root (by omega))
    (outer_closing H root (by omega))

end SkewExistenceAyb.CutDomains
