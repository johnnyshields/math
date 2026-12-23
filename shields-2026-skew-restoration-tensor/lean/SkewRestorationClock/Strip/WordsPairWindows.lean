/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairWindows.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Strip.WordsPairP4Flip
import SkewRestorationClock.Strip.WordsPairP3StripEnds

/-!
# `lem:windows` at the `Setting`s of the new pairs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the windows of the mate occurrences agree with the cell windows.

`sourceEnds_of_lh`: `SourceEnds` of a `Setting` whose source profile is a translate of `ω ∘ A` with
`LargeHeights` (`stripEnds_of_largeHeights`).  `p3_windows`, `q4_windows`, `n6_windows_two`,
`p4_windows` are `windows_of_ends` with the `ParentCuts` of the Settings (`p3_parentCuts`,
`q4_parentCuts`, `n6_setting_two`, `p4_parentCuts`) and these `SourceEnds`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Grid
  SkewRestorationClock.Cell

/-- **`SourceEnds` of a `Setting` with a composite source and `LargeHeights`.** -/
theorem sourceEnds_of_lh {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (S : Windows.Setting p w s f P₁ P₂) {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} {v : ℤ × ℤ} {t : ℕ}
    (hA : IsConnectedSkew A) (hcells : P₁.cells = translate v (ω.compose A))
    (hLH : LargeHeights (ω.compose A) p ω.width (Prof.span P₁)) (ht : 1 ≤ t)
    (hs : s = t * p + ω.width) : S.SourceEnds :=
  S.sourceEnds_of_strips (S.stripEnds_of_largeHeights hω hp hf hA row1_connected hcells hLH ht hs)

theorem q4_sourceEnds {f : Lambda} (S : Windows.Setting 4 2 6 f q4Src q4Mate) : S.SourceEnds := by
  obtain ⟨v, hv⟩ := q4Src_hv
  exact sourceEnds_of_lh S markP4W2_legal markP4W2_period (by norm_num) outers_connected.1
    (eq_translate_symm hv) (t := 1)
    (by rw [q4Src_span, markP4W2_width]; exact p4w2_src_largeHeights) le_rfl
    (by rw [markP4W2_width])

theorem n6_sourceEnds {f : Lambda} (S : Windows.Setting 4 2 6 f n6Src n6Mate) : S.SourceEnds := by
  obtain ⟨v, hv⟩ := n6Src_hv
  exact sourceEnds_of_lh S markP4W2_legal markP4W2_period (by norm_num) m6_outers.1
    (eq_translate_symm hv) (t := 1)
    (by rw [n6Src_span, markP4W2_width]; exact n6_largeHeights_src) le_rfl
    (by rw [markP4W2_width])

theorem p4_sourceEnds {f : Lambda} (S : Windows.Setting 4 1 5 f p4Src p4Mate) : S.SourceEnds :=
  sourceEnds_of_lh S p4Mark'_legal p4Mark'_period (by norm_num) (v := 0) p4OuterS_connected
    (by rw [translate_zero]; exact p4Src_cells) (t := 1)
    (by rw [p4Src_span, p4Mark'_width]; exact p4Src_largeHeights) le_rfl
    (by rw [p4Mark'_width])

/-- The mate `p4Mate` has one occurrence of span `5`. -/
theorem p4_mate_occ_r {f : Lambda} (O : ProfileOcc p4Mate f 5) : O.r ≤ 1 :=
  occ_r_le_one_of_unique (B := p4Mark'.compose p4OuterM) (a₀ := 4)
    ⟨0, by rw [translate_zero]; exact p4Mate_cells.symm⟩
    (by rw [p4Mate_span]; decide +kernel) O

/-- **`ParentCuts` of the `Setting` of the `N = 17` pair.** -/
theorem p4_parentCuts {f : Lambda} (S : Windows.Setting 4 1 5 f p4Src p4Mate)
    (hi : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 4) : S.ParentCuts := by
  have hr1 := p4_mate_occ_r S.O₂
  have hr : S.O₂.r = 1 := by have := S.O₂.r_pos; omega
  obtain ⟨i, hi1, hi2⟩ := hi
  have hi0 : i = 0 := by omega
  subst hi0
  have he : S.O₂.e 0 = 9 := by rw [S.O₂.e_eq 0 (by omega), hi2]
  refine ⟨by norm_num, by rw [p4Mate_span]; norm_num, ?_, ?_, ?_⟩
  · unfold Bal below; decide +kernel
  · unfold Bal below; decide +kernel
  · rw [hr, Nat.sub_self, he, p4Mate_span]; norm_num

theorem p3_windows : ∃ S : Windows.Setting 3 1 4 (compProfile p3Mate_comp).schur p3Src p3Mate,
    ∀ k ≤ S.O₂.r, WindowsAgree 3 (S.cellOf k) p3Mate.cells := by
  obtain ⟨S, hi, -⟩ := p3_setting
  exact ⟨S, S.windows_of_ends (p3_parentCuts S hi) (p3_sourceEnds S)⟩

theorem q4_windows : ∃ S : Windows.Setting 4 2 6 (compProfile q4Mate_comp).schur q4Src q4Mate,
    ∀ k ≤ S.O₂.r, WindowsAgree 4 (S.cellOf k) q4Mate.cells := by
  obtain ⟨S, hi, -⟩ := q4_setting
  exact ⟨S, S.windows_of_ends (q4_parentCuts S hi) (q4_sourceEnds S)⟩

theorem n6_windows_two :
    ∃ S : Windows.Setting 4 2 6 (compProfile n6Mate_comp2).schur n6Src n6Mate,
      S.O₂.r = 2 ∧ ∀ k ≤ S.O₂.r, WindowsAgree 4 (S.cellOf k) n6Mate.cells := by
  obtain ⟨S, hr, hcuts⟩ := n6_setting_two
  exact ⟨S, hr, S.windows_of_ends hcuts (n6_sourceEnds S)⟩

theorem p4_windows : ∃ S : Windows.Setting 4 1 5 (compProfile p4Mate_comp).schur p4Src p4Mate,
    ∀ k ≤ S.O₂.r, WindowsAgree 4 (S.cellOf k) p4Mate.cells := by
  obtain ⟨S, hi, -⟩ := p4_setting
  exact ⟨S, S.windows_of_ends (p4_parentCuts S hi) (p4_sourceEnds S)⟩

end SkewRestorationClock.Strip
