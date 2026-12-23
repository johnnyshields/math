/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairWitnessN11

/-!
# The `N = 11` mate has no large component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`): the lemma is stated for a positive component of span at least `p`.

`n11_no_large_comp`: every positive component `[A, B]` of the proper flags of `n11Mate` has
`B - A < 3 = p`.  The hypotheses `h0`, `hl` of `lem_free_action_native_closed` are therefore not
met at this pair (`p = 3`), although `n11_freeHead_dev` holds there.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Compensation SkewRestorationClock.Windows SkewRestorationClock.Cell

theorem n11_no_large_comp :
    ∀ A B, IsPosComp (profRows n11Mate, profCols n11Mate) A B → B - A < 3 := by
  intro A B h
  have hb := (posComp_b h).1
  rw [n11Mate_rows, n11Mate_cols] at h
  rw [n11Mate_rows] at hb
  rw [isPosComp_iff_bdd] at h
  have hB : B ∈ ({2, 5, 6, 8, 9} : Finset ℕ) := by simpa using hb
  have hB9 : B < 10 := by simp at hB; omega
  have key : ∀ B < 10, ∀ A < B,
      (hAt (({2, 5, 6, 8, 9} : Finset ℕ), ({1, 3, 6, 7, 9} : Finset ℕ)) A = 0 ∧
        (∀ j < B, A ≤ j →
          0 < hAt (({2, 5, 6, 8, 9} : Finset ℕ), ({1, 3, 6, 7, 9} : Finset ℕ)) (j + 1)) ∧
        hAt (({2, 5, 6, 8, 9} : Finset ℕ), ({1, 3, 6, 7, 9} : Finset ℕ)) (B + 1) = 0) →
      B - A < 3 := by
    decide +kernel
  exact key B hB9 A h.1 h.2

end SkewRestorationClock.Grid
