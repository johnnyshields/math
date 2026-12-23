/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinWindowsP4Flip.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Strip.WordsPairWindows

/-!
# `lem:windows` at the `Setting` of the `N = 17` pair with the roles exchanged

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their first and last `p`-diagonal windows agree in order with those of `H`."

`Cell.p4_setting` has source `p4Src` and mate `p4Mate`; `Strip.p4Flip_setting` exchanges them.  Here
the mate is `p4Src`, with the one component `[8, 13]`: `p4Flip_mate_occ_r` (one occurrence),
`p4Flip_parentCuts` (`ParentCuts`), `p4Flip_sourceEnds` (`SourceEnds` from `stripEnds_of_largeHeights`
over `p4Mark' ∘ p4OuterM`), `p4Flip_windows` (`WindowsAgree`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Cell

/-- The mate `p4Src` has one occurrence of span `5`. -/
theorem p4Flip_mate_occ_r {f : Lambda} (O : ProfileOcc p4Src f 5) : O.r ≤ 1 :=
  occ_r_le_one_of_unique (B := p4Mark'.compose p4OuterS) (a₀ := 8)
    ⟨0, by rw [translate_zero]; exact p4Src_cells.symm⟩
    (by rw [p4Src_span]; decide +kernel) O

/-- **`ParentCuts` of the `Setting` with the roles exchanged.** -/
theorem p4Flip_parentCuts {f : Lambda} (S : Setting 4 1 5 f p4Mate p4Src)
    (hi : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 8) : S.ParentCuts := by
  have hr1 := p4Flip_mate_occ_r S.O₂
  have hr : S.O₂.r = 1 := by have := S.O₂.r_pos; omega
  obtain ⟨i, hi1, hi2⟩ := hi
  have hi0 : i = 0 := by omega
  subst hi0
  have he : S.O₂.e 0 = 13 := by rw [S.O₂.e_eq 0 (by omega), hi2]
  refine ⟨by norm_num, by rw [p4Src_span]; norm_num, ?_, ?_, ?_⟩
  · unfold Bal below; decide +kernel
  · unfold Bal below; decide +kernel
  · rw [hr, Nat.sub_self, he, p4Src_span]

/-- `SourceEnds` for every `Setting 4 1 5 f p4Mate p4Src`. -/
theorem p4Flip_sourceEnds {f : Lambda} (S : Setting 4 1 5 f p4Mate p4Src) : S.SourceEnds :=
  S.sourceEnds_of_strips (S.stripEnds_of_largeHeights p4Mark'_legal p4Mark'_period (by norm_num)
    (A := p4OuterM) (v := 0) p4OuterM_connected row1_connected
    (by rw [translate_zero]; exact p4Mate_cells) (t := 1)
    (by rw [p4Mate_span, p4Mark'_width]; exact p4Mate_largeHeights) le_rfl
    (by rw [p4Mark'_width]))

/-- `lem:windows`, second clause, at the `Setting` of the `N = 17` pair with the roles exchanged. -/
theorem p4Flip_windows :
    ∃ S : Setting 4 1 5 (compProfile p4Src_comp).schur p4Mate p4Src,
      ∀ k ≤ S.O₂.r, WindowsAgree 4 (S.cellOf k) p4Src.cells := by
  obtain ⟨S, hi, -⟩ := p4Flip_setting
  exact ⟨S, S.windows_of_ends (p4Flip_parentCuts S hi) (p4Flip_sourceEnds S)⟩

end SkewRestorationClock.Windows
