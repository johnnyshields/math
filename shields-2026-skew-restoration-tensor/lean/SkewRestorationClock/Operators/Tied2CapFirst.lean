/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CapFirst.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CapBoard
import SkewRestorationClock.Operators.Tied2SigRev
import SkewRestorationClock.Operators.Tied2CaseSplit
import SkewRestorationClock.Ribbon.HeadFlags
import SkewRestorationClock.Operators.MiddleCount

/-!
# The first component of a neutral head is a signature

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:suffix`): the first neutral component `[0, B]`.  The window board of a
cut window has the heights of the board shifted by the window start (`hAt_headBoard`), so a positive
component `[0, B]` of the window board is a positive component `[a, a + B]` of the board, hence a block
opening at `a` of span `B`, hence an initial signature of span `B` (`readSig_of_block`).  If no signature of
span above `d` occurs at the window, then `B ≤ d` (`first_component_le`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon

/-- The heights of the window board are the heights of the board shifted by the window start. -/
theorem hAt_headBoard {m a w k : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hw : a + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)) (hk : k ≤ w + 1) :
    hAt (boardFlags (headBoard e hweak hw hb1 hb2)) k = hAt (boardFlags e) (a + k) := by
  classical
  have ha : cross e a = 0 := cross_zero_of hb1
  rw [hAt_boardFlags e hweak, cross_win e hweak hw hk ha, hAt_eq_card]
  unfold headBoard
  rw [boardFlags_winPair_cols, boardFlags_winPair_rows]
  simp [Finset.filter_map, Finset.card_map, Function.comp_def]

/-- **The first component of a window head is at most the largest signature.** -/
theorem first_component_le {m w a d : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hw : a + (w + 1) ≤ m + 1)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1))
    (hmax : ∀ d', d < d' → d' ≤ w → ¬ ReadSig L a d') :
    ∀ B, IsPosComp (boardFlags (headBoard e hweak hw hb1 hb2)) 0 B → B ≤ d := by
  classical
  intro B hB
  by_contra hlt
  push_neg at hlt
  obtain ⟨hB0, hN0, hNpos, hNend⟩ := hB
  -- `B ≤ w`: the window board is balanced at `w + 1`
  have hBw : B ≤ w := by
    by_contra hbw
    have h1 := hNpos w (by omega) (by omega)
    rw [hAt_headBoard e hweak hw hb1 hb2 (by omega), hAt_boardFlags e hweak] at h1
    have h2 : cross e (a + (w + 1)) = 0 := cross_zero_of hb2
    rw [show a + (w + 1) = a + (w + 1) from rfl, h2] at h1
    simp at h1
  have hP : IsPosComp (boardFlags e) a (a + B) := by
    refine ⟨by omega, ?_, fun j hj hjb => ?_, ?_⟩
    · have := hN0
      rw [hAt_headBoard e hweak hw hb1 hb2 (by omega)] at this
      simpa using this
    · have := hNpos (j - a) (by omega) (by omega)
      rw [hAt_headBoard e hweak hw hb1 hb2 (by omega)] at this
      rwa [show a + (j - a + 1) = j + 1 by omega] at this
    · have := hNend
      rw [hAt_headBoard e hweak hw hb1 hb2 (by omega)] at this
      rwa [show a + (B + 1) = a + B + 1 by omega] at this
  obtain ⟨s, hs, hst, -, -, -⟩ := (isPosComp_iff e hweak a (a + B)).mp hP
  obtain ⟨P⟩ := exists_posBlock he hweak hP s hs
  have hspan := spanOf_local_block he hweak hP s hs P
  have := readSig_of_block he hweak hL s hs hst P (d := B) (by omega)
  exact hmax B hlt hBw this.2

end SkewRestorationClock.Operators
