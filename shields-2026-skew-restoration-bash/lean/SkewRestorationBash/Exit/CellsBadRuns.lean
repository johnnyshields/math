/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFreeCuts
import SkewRestorationBash.Exit.CellsThreeBandStatement

/-!
# Bad grids and their maximal runs

The paper's definition: ``Suppose the current target at grid \(j\) is bad, hence double free in both
actual and source.''  A pair of heads at a grid is bad when it is not native, and the argument shows
it is then double free.  Here a grid is **bad** when it is free in all four reads (the actual pair
\(H\), its half-turn, and the source pair) and the mate's head window differs from the source's.

For each maximal run of consecutive bad grids the nodes carry the run theorem, with the grids just
before and after the run not bad; those two grids enter only through the entering and exit
equations.  The decomposition is combinatorial: every bad grid lies in a maximal run.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **A bad grid.**  Free in the mate, its half-turn, the source and its half-turn, with the mate's head
window different from the source's. -/
def IsBadGrid {F H : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w g : ℕ) : Prop :=
  FreeAt H p w g ∧ FreeAt (rotate H) p w g ∧ FreeAt F p w g ∧ FreeAt (rotate F) p w g ∧
    headWin hHT p w g ≠ headWin hFT p w g

/-- **Every bad grid lies in a maximal run of bad grids.**  The run `[ℓ, r]` contains the grid, every
grid of it is bad, and the grid before and the grid after are not bad.  Bad grids are positive. -/
theorem exists_maximal_run (bad : ℕ → Prop) (hpos : ∀ g, bad g → 1 ≤ g) (M : ℕ)
    (hbd : ∀ g, bad g → g < M) {j : ℕ} (hj : bad j) :
    ∃ ℓ r : ℕ, ℓ ≤ j ∧ j ≤ r ∧ (∀ g, ℓ ≤ g → g ≤ r → bad g) ∧ ¬ bad (ℓ - 1) ∧ ¬ bad (r + 1) := by
  classical
  -- the least start: descend while the previous grid is bad
  have hstart : ∃ ℓ, ℓ ≤ j ∧ (∀ g, ℓ ≤ g → g ≤ j → bad g) ∧ ¬ bad (ℓ - 1) := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      by_cases hprev : bad (j - 1)
      · have h1 := hpos j hj
        have hj1 : j - 1 < j := by omega
        obtain ⟨ℓ, hℓ, hall, hnb⟩ := ih (j - 1) hj1 hprev
        refine ⟨ℓ, by omega, fun g h1 h2 => ?_, hnb⟩
        by_cases hgj : g = j
        · subst hgj; exact hj
        · exact hall g h1 (by omega)
      · exact ⟨j, le_rfl, fun g h1 h2 => by
          have : g = j := by omega
          subst this; exact hj, hprev⟩
  -- the greatest end: ascend while the next grid is bad, bounded by `M`
  have hend : ∃ r, j ≤ r ∧ (∀ g, j ≤ g → g ≤ r → bad g) ∧ ¬ bad (r + 1) := by
    have key : ∀ k, ∀ j', M - j' = k → bad j' → ∃ r, j' ≤ r ∧ (∀ g, j' ≤ g → g ≤ r → bad g) ∧ ¬ bad (r + 1) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro j' hk hj'
        by_cases hnext : bad (j' + 1)
        · have hlt := hbd _ hj'
          have hlt' := hbd _ hnext
          obtain ⟨r, hr, hall, hnb⟩ := ih (M - (j' + 1)) (by omega) (j' + 1) rfl hnext
          refine ⟨r, by omega, fun g h1 h2 => ?_, hnb⟩
          by_cases hgj : g = j'
          · subst hgj; exact hj'
          · exact hall g (by omega) h2
        · exact ⟨j', le_rfl, fun g h1 h2 => by
            have : g = j' := by omega
            subst this; exact hj', hnext⟩
    exact key _ _ rfl hj
  obtain ⟨ℓ, hℓ, hallℓ, hnbℓ⟩ := hstart
  obtain ⟨r, hr, hallr, hnbr⟩ := hend
  refine ⟨ℓ, r, hℓ, hr, fun g h1 h2 => ?_, hnbℓ, hnbr⟩
  by_cases hg : g ≤ j
  · exact hallℓ g h1 hg
  · exact hallr g (by omega) h2

end SkewRestorationBash
