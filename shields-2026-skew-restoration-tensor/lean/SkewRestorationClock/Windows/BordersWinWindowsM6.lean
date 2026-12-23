/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinWindowsM6.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinStripEndsM6

/-!
# `lem:windows`, second clause, at the `Setting` of the `p = 4`, `w = 1`, span `25` pair

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their first and last `p`-diagonal windows agree in order with those of `H`."

`m6_windows_two`: the `Setting 4 1 5` of the pair with two occurrences in the mate
(`m6_setting_two`) has `WindowsAgree 4 (S.cellOf k) m6Mate.cells` for every `k ≤ 2`.  The
hypotheses are `ParentCuts` (`m6_parentCuts`) and `SourceEnds` (`m6_sourceEnds_lh`); the mate is a
composite over an outer that is not a row.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Strip

theorem m6_windows_two :
    ∃ S : Setting 4 1 5 (compProfile m6Mate_comp2).schur m6Src m6Mate,
      S.O₂.r = 2 ∧ ∀ k ≤ S.O₂.r, WindowsAgree 4 (S.cellOf k) m6Mate.cells := by
  obtain ⟨S, hr, hcuts⟩ := m6_setting_two
  exact ⟨S, hr, S.windows_of_ends hcuts (m6_sourceEnds_lh S)⟩

end SkewRestorationClock.Windows
