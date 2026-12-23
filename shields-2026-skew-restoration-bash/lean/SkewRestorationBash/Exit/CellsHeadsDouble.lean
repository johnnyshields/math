/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPlacedChild

/-!
# Free grids split into double-free and singly-free

The paper: ``rs:terminal-high-blocks removes every bad pair except a double-free source zero/zero pair
of nonspanning native minor'' and ``\cref{subsec:singly-free-heads-h8} now returns all remaining
singly-free heads.''  A grid free in the mate is free in its half-turn, or a full child of the
half-turn starts at it or at the previous grid.  The first case is the double-free grid, where the run
theorem applies; the second is the singly-free head.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- Head words at the grids free in the mate **and** in its half-turn. -/
def CellsHeadsDoubleFree (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → 0 < ω.widthZ → ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        ¬ CellsStartsAt (rotate H) ω (j - 1) → ¬ CellsStartsAt (rotate H) ω j →
          CellsHeadWordsAt H ω s t j

/-- Head words at the grids free in the mate where a full child of the half-turn starts at the grid or
at the previous one. -/
def CellsHeadsSinglyFree (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → 0 < ω.widthZ → ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        (CellsStartsAt (rotate H) ω (j - 1) ∨ CellsStartsAt (rotate H) ω j) →
          CellsHeadWordsAt H ω s t j

/-- The free-grid head words from the double-free and the singly-free cases. -/
theorem cellsHeadsFree_of_split {n : ℕ} (hD : CellsHeadsDoubleFree n)
    (hS : CellsHeadsSinglyFree n) : CellsHeadsFree n := by
  intro F H χ hset ω hω hcen hw s t hph j hj1 hjM h1 h2
  by_cases h : CellsStartsAt (rotate H) ω (j - 1) ∨ CellsStartsAt (rotate H) ω j
  · exact hS F H χ hset ω hω hcen hw s t hph j hj1 hjM h1 h2 h
  · exact hD F H χ hset ω hω hcen hw s t hph j hj1 hjM h1 h2 (fun h' => h (Or.inl h'))
      (fun h' => h (Or.inr h'))

end SkewRestorationBash
