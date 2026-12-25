/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CutDomains.TwoCuts
import SkewExistenceAyb.Boxes.CutWordInstance

/-!
# The hypotheses of `two_cuts` on coequal words

Two coequal words of span `16` satisfy `CutHeading` with `b = 3`, `c = 1`, a nonzero cycle, and
`LeafSlabs`; so `two_cuts` applies to them.  Every position of these words is a cut: they have no
item of positive width, in particular no leaf and no wide item.
-/

namespace SkewExistenceAyb.CutDomains

open SkewExistenceAyb SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Boxes
  SkewExistenceAyb.Placements

theorem two_cuts_satisfiable :
    ∃ (F G : Diagram) (h : Coequal F G 16)
      (hreach : ∀ i j, i + j + 0 < 16 → SkewExistenceAyb.ent h.xM i j = 0)
      (B : ZMod 3 → HField), B ≠ 0 ∧ CutHeading h hreach 3 1 3 4 B ∧ LeafSlabs F 16 3 1 ∧
        ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = 3 := by
  obtain ⟨F, h, hreach, L, -, cuts⟩ := CutWord.words (N := 16) (by omega)
  have c : ((16 - 1 : ℕ) : ZMod 3) = 0 := by decide
  have v1 : CutWord.cycle 16 1 = 1 := by
    unfold CutWord.cycle
    rw [c, ite_eq_left rfl, ite_eq_right (show ¬(1 : ZMod 3) = 0 by decide), sub_zero,
      Int.cast_one]
  have v2 : CutWord.cycle 16 2 = 0 := by
    unfold CutWord.cycle
    rw [c, ite_eq_right (show ¬(2 : ZMod 3) = 1 by decide),
      ite_eq_right (show ¬(2 : ZMod 3) = 0 by decide), sub_zero, Int.cast_zero]
  obtain ⟨n0, least⟩ := cycle_least 16 (by rw [v1]; exact one_ne_zero)
    (Or.inr (by rw [v2, v1]; exact zero_ne_one))
  have H : CutHeading h hreach 3 1 3 4 (CutWord.cycle 16) :=
    { facts := L
      cb := by omega
      long := by decide
      least := least
      bA := le_rfl
      AN := by omega
      bdA := dvd_rfl
      cutA := cuts _ (by omega)
      bC := by omega
      CN := by omega
      bdC := by decide
      cutC := cuts _ (by omega) }
  have leaf : LeafSlabs F 16 3 1 := leafSlabs_of_cuts (by omega) cuts
  exact ⟨F, _, h, hreach, _, n0, H, leaf, two_cuts H n0 leaf⟩

end SkewExistenceAyb.CutDomains
