/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Probes.LayoutTInstance
import SkewRestorationClock.Probes.N6FFinal
import SkewRestorationClock.Probes.Q4Final

/-!
# The thin run of conjunct 3 of `NonribbonLayoutT'` at the held pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid» (`lem:private-return`).

A thin run `(j₀, M)` through the free consecutive windows `i`, `i + 1` of a layout (`j₀ ≤ i < j₀ + M`,
`j₀ + M + 1 ≤ N_D`, `heightB D k = heightB D (N_D - k - 1) = 1` for `j₀ ≤ k ≤ j₀ + M`) needs
`heightB D k = 1` at `k = i`, `i + 1`, `N_D - i - 1`, `N_D - i - 2` (`thinRun_necessary`).  For the outer `D` of the chart
of the source of each held pair and the free consecutive windows of its trial layout this fails:
`p4Src`, `q4Src` (`D = (…)` of heights `1,1,2,1`, windows `2,3`), `p4Mate` flipped (heights `1,2,1,1`, windows `0,1`),
`n6Src` (heights `1,1,2,1,2,1`, windows `4,5`), `n6Mate` flipped (heights `1,2,1,2,1,1`, windows `0,1`).

Sorry-free.
-/

namespace SkewRestorationClock.Probes

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell

/-- A thin run through `i`, `i + 1` forces thin diagonals at `i`, `i + 1` and their mirrors. -/
theorem thinRun_necessary {D : Diagram} {i : ℕ} (hi : i + 2 ≤ span D)
    (h : ∃ j₀ M : ℕ, j₀ ≤ i ∧ i < j₀ + M ∧ j₀ + M + 1 ≤ span D ∧
      ∀ k, j₀ ≤ k → k ≤ j₀ + M → heightB D k = 1 ∧ heightB D (span D - k - 1) = 1) :
    heightB D i = 1 ∧ heightB D (i + 1) = 1 ∧ heightB D (span D - i - 1) = 1 ∧
      heightB D (span D - (i + 1) - 1) = 1 := by
  obtain ⟨j₀, M, h1, h2, h3, h4⟩ := h
  exact ⟨(h4 i h1 (by omega)).1, (h4 (i + 1) (by omega) (by omega)).1, (h4 i h1 (by omega)).2,
    (h4 (i + 1) (by omega) (by omega)).2⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem outer_heights :
    span srcP4 = 4 ∧ heightB srcP4 2 = 2 ∧ span p4OuterM = 4 ∧ heightB p4OuterM 1 = 2 ∧
    span m6SrcOuter = 6 ∧ heightB m6SrcOuter 4 = 2 ∧ span m6MateOuter = 6 ∧
      heightB m6MateOuter 1 = 2 := by
  decide +kernel

/-- `p4Src` / `q4Src` (outers of heights `1,1,2,1`), free windows `2`, `3`: no thin run. -/
theorem noRun_p4 : ¬ ∃ j₀ M : ℕ, j₀ ≤ 2 ∧ 2 < j₀ + M ∧ j₀ + M + 1 ≤ span p4OuterS ∧
    ∀ k, j₀ ≤ k → k ≤ j₀ + M →
      heightB p4OuterS k = 1 ∧ heightB p4OuterS (span p4OuterS - k - 1) = 1 := fun h => by
  have := (thinRun_necessary (by have := p4_outerS_data.2.2.2.1; omega) h).1
  have h2 := p4_outerS_data.2.2.2.2.2.2.1
  omega

theorem noRun_q4 : ¬ ∃ j₀ M : ℕ, j₀ ≤ 2 ∧ 2 < j₀ + M ∧ j₀ + M + 1 ≤ span srcP4 ∧
    ∀ k, j₀ ≤ k → k ≤ j₀ + M →
      heightB srcP4 k = 1 ∧ heightB srcP4 (span srcP4 - k - 1) = 1 := fun h => by
  obtain ⟨hs, h2, -⟩ := outer_heights
  have := (thinRun_necessary (by omega) h).1
  omega

theorem noRun_pf : ¬ ∃ j₀ M : ℕ, j₀ ≤ 0 ∧ 0 < j₀ + M ∧ j₀ + M + 1 ≤ span p4OuterM ∧
    ∀ k, j₀ ≤ k → k ≤ j₀ + M →
      heightB p4OuterM k = 1 ∧ heightB p4OuterM (span p4OuterM - k - 1) = 1 := fun h => by
  obtain ⟨-, -, hs, h2, -⟩ := outer_heights
  have := (thinRun_necessary (i := 0) (by omega) h).2.1
  rw [zero_add] at this
  omega

theorem noRun_n6 : ¬ ∃ j₀ M : ℕ, j₀ ≤ 4 ∧ 4 < j₀ + M ∧ j₀ + M + 1 ≤ span m6SrcOuter ∧
    ∀ k, j₀ ≤ k → k ≤ j₀ + M →
      heightB m6SrcOuter k = 1 ∧ heightB m6SrcOuter (span m6SrcOuter - k - 1) = 1 := fun h => by
  obtain ⟨-, -, -, -, hs, h2, -⟩ := outer_heights
  have := (thinRun_necessary (by omega) h).1
  omega

theorem noRun_nf : ¬ ∃ j₀ M : ℕ, j₀ ≤ 0 ∧ 0 < j₀ + M ∧ j₀ + M + 1 ≤ span m6MateOuter ∧
    ∀ k, j₀ ≤ k → k ≤ j₀ + M →
      heightB m6MateOuter k = 1 ∧ heightB m6MateOuter (span m6MateOuter - k - 1) = 1 := fun h => by
  obtain ⟨-, -, -, -, -, -, hs, h2⟩ := outer_heights
  have := (thinRun_necessary (i := 0) (by omega) h).2.1
  rw [zero_add] at this
  omega

end SkewRestorationClock.Probes
