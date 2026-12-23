/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPrivM6Layout.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Strip.WordsPairP4W2M6
import SkewRestorationClock.Strip.WordsPrivP3Layout

/-!
# The trial layout and the large components at the `p = 4`, `w = 1`, `N = 25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`).

The mate `m6Mate` (the composite `markP4W1 ∘ m6MateOuter`, `M = 6`) has two positive components of
span `5 = p + w`, `[4, 9]` and `[12, 17]`: the grid intervals of two cell children at the coarse
positions `1` and `3`.  `m6Layout` is the `TrialLayout 2 6 m6A (fun _ => cellD)` of the trial;
`m6_kids` is `LargeAreChildren m6Mate 4 1 2 m6A (fun _ => 1)`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Probes

/-- The coarse positions of the two children. -/
def m6A : ℕ → ℕ := fun i => if i = 0 then 1 else 3

theorem m6Layout : TrialLayout 2 6 m6A (fun _ => cellD) where
  pos := by norm_num
  conn := fun _ _ => cellD_connected
  start := fun i hi => by interval_cases i <;> simp [m6A]
  fin := fun i hi => by interval_cases i <;> simp [m6A, cellD_span]
  disj := fun i j hij hj => by
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    subst hi; subst hj'
    simp [m6A, cellD_span]

theorem m6_largeHeights_mate : LargeHeights (markP4W1.compose m6MateOuter) 4 1 25 :=
  largeHeights_of_key (by decide +kernel)

-- the decidability instance of the nested bounded quantifiers needs a larger budget
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
-- (same reason)
/-- **Every positive component of span at least `p` of the mate is the interval of a child.** -/
theorem m6_kids : LargeAreChildren m6Mate 4 1 2 m6A (fun _ => 1) := by
  intro A B hc hs
  have hv := m6Mate_hv
  have hLH : LargeHeights (markP4W1.compose m6MateOuter) 4 1 (Prof.span m6Mate) := by
    rw [m6Mate_span]; exact m6_largeHeights_mate
  obtain ⟨-, hb, -, -⟩ := posComp_grid_of_largeHeights hv hLH hc hs
  have ha1 : 1 ≤ A := cols_pos m6Mate (posComp_a hc).1
  obtain ⟨h0, hpos, hend⟩ := heights_of_isPosComp m6Mate hv ha1 hb hc
  have key : ∀ a < 25, ∀ b < 25, (1 ≤ a ∧ a + 4 ≤ b ∧
      heightB (markP4W1.compose m6MateOuter) (a - 1) = 1 ∧
      heightB (markP4W1.compose m6MateOuter) b = 1 ∧
      ∀ j < b, a ≤ j → 2 ≤ heightB (markP4W1.compose m6MateOuter) j) →
      (a = 4 ∧ b = 9) ∨ (a = 12 ∧ b = 17) := by
    decide +kernel
  rw [m6Mate_span] at hb
  rcases key A (by omega) B hb
      ⟨ha1, by omega, h0, hend, fun j hj1 hj2 => hpos j hj2 hj1⟩ with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨0, by omega, by simp [m6A, e1], by simp [m6A, e2]⟩
  · exact ⟨1, by omega, by simp [m6A, e1], by simp [m6A, e2]⟩

end SkewRestorationClock.Strip
