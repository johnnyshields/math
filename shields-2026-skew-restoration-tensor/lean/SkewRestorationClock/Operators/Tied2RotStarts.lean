/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2RotStarts.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2RotCast
import SkewRestorationClock.Operators.Tied2Oriented
import SkewRestorationClock.Operators.Tied2SelInclWire

/-!
# The half-turn boards: starts of a color

The starts of a prime color of a board depend only on its flags and the length
(`startsColor_eq_startsOf`).  The flags of the plain board of `P.rotate` are those of the turned board of
`P` and the flags of its turned board are those of the plain board of `P` (`rot_flags`,
`rot_flags_turn`), so the starts of a prime color in the two readings of the half-turn are those of the
turned and the plain reading of the source (`rot_startsColor`, `rot_startsColor_turn`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon

theorem startsColor_flags_eq {m1 m2 : ℕ} (hm : m1 = m2) {C1 I1 : Finset (Fin (m1 + 1))}
    {C2 I2 : Finset (Fin (m2 + 1))} {e1 : C1 ≃ I1} {e2 : C2 ≃ I2}
    (he1 : ∀ c d : C1, ((c : Fin (m1 + 1)) : ℕ) < (d : Fin (m1 + 1)) →
      ((e1 c : Fin (m1 + 1)) : ℕ) < ((e1 d : Fin (m1 + 1)) : ℕ))
    (hw1 : ∀ c : C1, ((c : Fin (m1 + 1)) : ℕ) ≤ ((e1 c : Fin (m1 + 1)) : ℕ))
    (he2 : ∀ c d : C2, ((c : Fin (m2 + 1)) : ℕ) < (d : Fin (m2 + 1)) →
      ((e2 c : Fin (m2 + 1)) : ℕ) < ((e2 d : Fin (m2 + 1)) : ℕ))
    (hw2 : ∀ c : C2, ((c : Fin (m2 + 1)) : ℕ) ≤ ((e2 c : Fin (m2 + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (hf : boardFlags e1 = boardFlags e2) : startsColor e1 s = startsColor e2 s := by
  subst hm
  rw [startsColor_eq_startsOf he1 hw1 hs, startsColor_eq_startsOf he2 hw2 hs, hf]

/-- **The flags of the plain board of the half-turn are those of the turned board.** -/
theorem rot_flags {r : ℕ} (P : Profile (r + 1)) {CF IF : Finset (Fin (Prof.span P + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) CF IF)
    (h0F : (0 : Fin (Prof.span P + 1)) ∉ CF) (hlF : Fin.last (Prof.span P) ∉ IF)
    {CF' IF' : Finset (Fin (Prof.span P.rotate + 1))}
    (hF' : IsPaddedInverse (mulMat (Prof.span P.rotate) jtSeries) (Prof.properPaddedInverse P.rotate)
      CF' IF')
    (eF : CF ≃ IF) (eF' : CF' ≃ IF') : boardFlags eF' = boardFlags (turnPair eF) := by
  obtain ⟨hF2, -, -⟩ := board_antiT hF h0F hlF
  have hF2' : IsPaddedInverse (mulMat (Prof.span P) jtSeries)
      ((SkewRestorationClock.Domino.span_rotate_eq P) ▸ Prof.properPaddedInverse P.rotate)
      (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
    rw [properPaddedInverse_rotate]; exact hF2
  obtain ⟨h1, h2⟩ := natSet_sel_cast (SkewRestorationClock.Domino.span_rotate_eq P) hF' hF2'
  unfold boardFlags
  refine Prod.ext ?_ ?_
  · have := h2.symm
    unfold natSet at this
    simpa using this
  · have := h1.symm
    unfold natSet at this
    simpa using this

/-- **The flags of the turned board of the half-turn are those of the plain board.** -/
theorem rot_flags_turn {r : ℕ} (P : Profile (r + 1)) {CF IF : Finset (Fin (Prof.span P + 1))}
    (hF : IsPaddedInverse (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) CF IF)
    (h0F : (0 : Fin (Prof.span P + 1)) ∉ CF) (hlF : Fin.last (Prof.span P) ∉ IF)
    {CF' IF' : Finset (Fin (Prof.span P.rotate + 1))}
    (hF' : IsPaddedInverse (mulMat (Prof.span P.rotate) jtSeries) (Prof.properPaddedInverse P.rotate)
      CF' IF')
    (eF : CF ≃ IF) (eF' : CF' ≃ IF') : boardFlags (turnPair eF') = boardFlags eF := by
  rw [boardFlags_turn, rot_flags P hF h0F hlF hF' eF eF', boardFlags_turn,
    SkewRestorationClock.Domino.span_rotate_eq P]
  exact revFlags_revFlags (boardFlags_le eF).1 (boardFlags_le eF).2

end SkewRestorationClock.Operators
