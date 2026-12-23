/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivP3Layout.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsPairWindows
import SkewRestorationClock.Probes.TrialWitness
import SkewRestorationClock.Grid.LargePrimeOccurrences

/-!
# The trial layout and the large components at the `p = 3`, `w = 1`, `N = 22` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

The mate `p3Mate` has one large positive component `[12, 16]` (span `4 = p + w`), the grid interval
of one child (a cell) at the coarse position `4`, besides the small components `[6, 7]`, `[18, 19]`.
`p3Layout` is the `TrialLayout 1 7 p3A (fun _ => cellD)` of the trial; `p3_kids` is
`LargeAreChildren p3Mate 3 1 1 p3A (fun _ => 1)`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes

/-- The coarse position of the single child. -/
def p3A : ℕ → ℕ := fun _ => 4

theorem p3Layout : TrialLayout 1 7 p3A (fun _ => cellD) where
  pos := by norm_num
  conn := fun _ _ => cellD_connected
  start := fun i _ => by simp [p3A]
  fin := fun i _ => by simp [p3A, cellD_span]
  disj := fun i j hij hj => by omega

/-- **Every positive component of span at least `p` of the mate is the interval of the child.** -/
theorem p3_kids : LargeAreChildren p3Mate 3 1 1 p3A (fun _ => 1) := by
  intro A B hc hs
  have hv := p3Mate_hv
  have hLH : LargeHeights (markP3W1.compose matP3A) 3 1 (Prof.span p3Mate) := by
    rw [p3Mate_span]; exact p3w1_matA_largeHeights
  obtain ⟨-, hb, -, -⟩ := posComp_grid_of_largeHeights hv hLH hc hs
  have ha1 : 1 ≤ A := cols_pos p3Mate (posComp_a hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp p3Mate hv ha1 hb hc
  have key : ∀ a < 22, ∀ b < 22, (1 ≤ a ∧ a + 3 ≤ b ∧
      heightB (markP3W1.compose matP3A) (a - 1) = 1 ∧ heightB (markP3W1.compose matP3A) b = 1 ∧
      ∀ j < b, a ≤ j → 2 ≤ heightB (markP3W1.compose matP3A) j) → a = 12 ∧ b = 16 := by
    decide +kernel
  rw [p3Mate_span] at hb
  obtain ⟨e1, e2⟩ := key A (by omega) B hb
    ⟨ha1, by omega, h0, hend, fun j hj1 hj2 => hpos j hj2 hj1⟩
  exact ⟨0, by omega, by simp [p3A, e1], by simp [p3A, e2]⟩

end SkewRestorationClock.Strip
