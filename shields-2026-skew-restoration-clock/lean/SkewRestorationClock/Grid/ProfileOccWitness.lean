/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.ProfileOccFlags
import SkewRestorationClock.Strip.WordsWitnessAlg

/-!
# A non-vacuity instance of `profileOcc_of_flags`

On the profile of the witness of `Strip.WordsGridWitness` (outer `(3,3,2)/(1)`, chart-figure mark,
`p = 3`, `w = 2`) the proper flags have the positive components `[3, 8]` and `[9, 14]` of function
`witnessF` (`witness_profileOcc`).  `profileOcc_of_flags` applies to the component `[3, 8]`: its
hypothesis is satisfied and its conclusion is a `ProfileOcc` with a positive number of occurrences.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows

theorem profileOcc_of_flags_witness :
    ∃ (n : ℕ) (P : Profile n) (A B : ℕ) (h : IsPosComp (profRows P, profCols P) A B),
      ∃ O : ProfileOcc P (compProfile h).schur (B - A), 0 < O.r := by
  obtain ⟨O, hr⟩ := Strip.witness_profileOcc
  have h := O.flags.comp 0 (by omega)
  obtain ⟨O', -⟩ := profileOcc_of_flags _ h
  exact ⟨_, _, _, _, h, O', O'.r_pos⟩

end SkewRestorationClock.Grid
