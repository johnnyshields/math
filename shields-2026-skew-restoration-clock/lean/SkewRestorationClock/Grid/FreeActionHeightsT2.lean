/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.T2Pair
import SkewRestorationClock.Grid.ChartLayout

/-!
# A free head of the mate does not give height `1` at the head of the chart's outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1`): the base height `heightB D 1 = 1` of the outer `D` of a chart source
is not a consequence of the freeness of the head `1` in the mate.

Pair of `Grid/T2Pair` with the roles exchanged: the source is `t2Mate = pairMark ∘ t2OuterM`, a
chart with outer `t2OuterM` (span `5`, `p = 3`, `w = 2`), the mate is `t2Src`, with the single large
component `[6, 14]` (`t = 2`).  The head `1` is free in `t2Src` (`t2Src_head1_free`: no large
component `a ≤ 1 ≤ a + l`), and `heightB t2OuterM 1 = 2` (`heightB_t2OuterM_one`), so the source
board has a large interval `[1, 3]` covering the head `1`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Windows

/-- The head `1` is not covered by a large component of `t2Src`. -/
theorem t2Src_head1_free : ∀ a₀ l, LargeComp t2Src 3 2 a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l) := by
  intro a₀ l hLC ⟨h1, h2⟩
  have hpos := hLC.pos
  obtain ⟨A, B, hc, hp, hA, hB⟩ := hLC
  have ha : a₀ = 1 := by omega
  subst ha
  have h6 := hc.2.2.1 5 (by omega) (by omega)
  have : ¬ (0 < hAt (profRows t2Src, profCols t2Src) 6) := by decide +kernel
  exact this h6

/-- The second diagonal of the outer of the source has height `2`. -/
theorem heightB_t2OuterM_one : heightB t2OuterM 1 = 2 := by decide +kernel

end SkewRestorationClock.Grid
