/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinB20.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinHeadLayoutRot
import SkewRestorationClock.Cell.PairN20bOcc

/-!
# `lem:windows` and the head layout at the `N = 20` pair with a cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and `lem:private-return`, at the `Setting` `b20_setting` (`p = 3`, `w = 2`, span
`5`; source `b20Partner`, mate `b20Mate`, composites of `pairMark` with the nonribbon outers
`b20OuterP`, `b20OuterM`; the mate cell is `[9, 14]`, the first opening exceeds `s`).

* `b20_stripEnds`, `b20_sourceEnds`, `b20_chainSource` (`stripEnds_of_largeHeights`),
  `b20_parentCuts`, `b20_windows`;
* `b20_mateWords` (`MateWindowWords` at the component), `b20_coveredHeads` (`CoveredHeadAt'` at its
  heads);
* `b20_headLayout`, `b20_rotate_headLayout`: `HeadLayoutG` of the mate and of its half-turn, the
  free heads (among them the first, with a nonspanning head) by `decide +kernel` on the flags.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

theorem b20Partner_hv : ∃ v, pairMark.compose b20OuterP = translate v b20Partner.cells :=
  exists_translate_of_normalize_eq b20Partner_composite.symm

theorem b20Mate_hv : ∃ v, pairMark.compose b20OuterM = translate v b20Mate.cells :=
  exists_translate_of_normalize_eq b20Mate_composite.symm

theorem b20OuterP_span : span b20OuterP = 6 := by decide +kernel

theorem b20OuterM_span : span b20OuterM = 6 := by decide +kernel

theorem b20_largeHeights_src : LargeHeights (pairMark.compose b20OuterP) 3 2 20 :=
  largeHeights_of_key (by decide +kernel)

theorem b20_stripEnds {f : Lambda} (S : Setting 3 2 5 f b20Partner b20Mate) {R : Diagram}
    (hR : IsConnectedSkew R) : S.StripEnds (pairMark.compose R) := by
  obtain ⟨v, hv⟩ := b20Partner_hv
  exact S.stripEnds_of_largeHeights pairMark_legal pairMark_period (by norm_num)
    b20OuterP_connected hR (eq_translate_symm hv) (t := 1)
    (by rw [b20Partner_span, pairMark_width]; exact b20_largeHeights_src) le_rfl
    (by rw [pairMark_width])

theorem b20_sourceEnds {f : Lambda} (S : Setting 3 2 5 f b20Partner b20Mate) : S.SourceEnds :=
  S.sourceEnds_of_strips (b20_stripEnds S b20OuterP_connected)

theorem b20_chainSource {f : Lambda} (S : Setting 3 2 5 f b20Partner b20Mate) : S.ChainSource :=
  S.chainSource_of_ends (by norm_num) (b20_sourceEnds S)

/-- The mate has one occurrence of span `5`. -/
theorem b20_mate_occ_r {f : Lambda} (O : ProfileOcc b20Mate f 5) : O.r ≤ 1 := by
  by_contra hr
  have hr2 : 1 < O.r := by omega
  have key : ∀ i, i < O.r → O.a (i + 1) = 9 := fun i hi => by
    have hc := O.flags.comp i hi
    have ei := O.e_eq i hi
    rw [ei] at hc
    exact b20Mate_span5 _ hc
  have h1 := key 0 (by omega)
  have h2 := key 1 hr2
  have h3 := O.flags.a_inc 0 (by omega)
  norm_num at h1 h2 h3
  omega

/-- **`ParentCuts` of the `Setting`.** -/
theorem b20_parentCuts {f : Lambda} (S : Setting 3 2 5 f b20Partner b20Mate)
    (hi : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 9) : S.ParentCuts := by
  have hr1 := b20_mate_occ_r S.O₂
  have hr : S.O₂.r = 1 := by have := S.O₂.r_pos; omega
  obtain ⟨i, hi1, hi2⟩ := hi
  have hi0 : i = 0 := by omega
  subst hi0
  have he : S.O₂.e 0 = 14 := by rw [S.O₂.e_eq 0 (by omega), hi2]
  refine ⟨by norm_num, by rw [b20Mate_span]; norm_num, ?_, ?_, ?_⟩
  · unfold Bal below; decide +kernel
  · unfold Bal below; decide +kernel
  · rw [hr, Nat.sub_self, he, b20Mate_span]; norm_num

theorem b20_windows :
    ∃ S : Setting 3 2 5 (compProfile b20Mate_comp).schur b20Partner b20Mate,
      ∀ k ≤ S.O₂.r, WindowsAgree 3 (S.cellOf k) b20Mate.cells := by
  obtain ⟨S, hi, -⟩ := b20_setting
  exact ⟨S, S.windows_of_ends (b20_parentCuts S hi) (b20_sourceEnds S)⟩

theorem b20_mateWords : ∃ S : Setting 3 2 5 (compProfile b20Mate_comp).schur b20Partner b20Mate,
    ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 3 ∧
      IsPosComp (profRows b20Mate, profCols b20Mate) (a * 3) (S.O₂.e i) ∧
        MateWindowWords b20Mate 3 (a * 3) (S.O₂.e i) := by
  obtain ⟨S, hW⟩ := b20_windows
  exact ⟨S, fun i hi => by
    obtain ⟨a, ha, -, h⟩ := S.mateWindowWords_of_windows hW (by norm_num) hi
    exact ⟨a, ha, h⟩⟩

theorem b20_coveredHeads :
    ∃ S : Setting 3 2 5 (compProfile b20Mate_comp).schur b20Partner b20Mate,
      ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 3 ∧
        ∀ j, a ≤ j → j ≤ a + 1 → Ribbon.CoveredHeadAt' b20Mate.cells 3 2 j := by
  obtain ⟨S, hW⟩ := b20_windows
  exact ⟨S, fun i hi => S.coveredHeads_of_composite_mate pairMark_legal pairMark_period
    (by norm_num) b20OuterM_connected b20Mate_hv pairMark_width (by norm_num) hW hi⟩

theorem b20_headLayout : HeadLayoutG b20Mate.cells 3 2 6 := by
  obtain ⟨S, hi, -⟩ := b20_setting
  have hW := S.windows_of_ends (b20_parentCuts S hi) (b20_sourceEnds S)
  exact S.headLayoutG_of_composite_mate pairMark_legal pairMark_period (by norm_num)
    b20OuterM_connected b20Mate_hv pairMark_width (by norm_num) hW (M := 6)
    (by rw [b20Mate_span]) (by norm_num) {3}
    (by
      intro a ha
      simp only [Finset.mem_singleton] at ha
      subst ha
      exact hi)
    (by rw [b20Mate_rows, b20Mate_cols]; decide +kernel)

theorem b20_rotate_headLayout : HeadLayoutG b20Mate.rotate.cells 3 2 6 :=
  headLayoutG_of_flags (by norm_num) (by norm_num) b20Mate.rotate
    (by rw [Domino.span_rotate_eq (P := b20Mate), b20Mate_span]) {2}
    (by
      rw [profRows_rotate, profCols_rotate, b20Mate_rows, b20Mate_cols, b20Mate_span]
      decide +kernel)
    (by
      rw [profRows_rotate, profCols_rotate, b20Mate_rows, b20Mate_cols, b20Mate_span]
      decide +kernel)

end SkewRestorationClock.Windows
