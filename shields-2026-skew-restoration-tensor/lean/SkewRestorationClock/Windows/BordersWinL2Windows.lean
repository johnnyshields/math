/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinL2Windows.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Windows.BordersWinL2Pair
import SkewRestorationClock.Grid.CoveredHeadLarge

/-!
# `lem:windows` and the covered heads at the pair with a component of two blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and `lem:private-return`, at the `Setting` `l2_setting` (`p = 3`, `w = 2`, span
`8 = 2 p + w`; source `l2Src`, mate `l2Mate`): the first instance with `l ≥ 2`.

* `l2_stripEnds`, `l2_sourceEnds`, `l2_chainSource` (`stripEnds_of_largeHeights` with `t = 2`),
  `l2_mate_occ_r`, `l2_parentCuts`, `l2_windows`;
* `l2_mateWords`: `MateWindowWords` at the component `[3, 11]`;
* `l2_coveredHeads_of_pitch`: with the conclusion of `thm:pitch` for the component (`PitchConclusion`,
  the induction hypothesis at the area of the source child), `CoveredHeadAt'` at the heads
  `1, 2, 3`, by `Grid.coveredHeadAt_of_component_pitch`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

theorem l2_stripEnds {f : Lambda} (S : Setting 3 2 8 f l2Src l2Mate) {R : Diagram}
    (hR : IsConnectedSkew R) : S.StripEnds (pairMark.compose R) := by
  obtain ⟨v, hv⟩ := l2Src_hv
  exact S.stripEnds_of_largeHeights pairMark_legal pairMark_period (by norm_num)
    l2OuterS_connected hR (eq_translate_symm hv) (t := 2)
    (by rw [l2Src_span, pairMark_width]; exact l2_largeHeights_src) (by norm_num)
    (by rw [pairMark_width])

theorem l2_sourceEnds {f : Lambda} (S : Setting 3 2 8 f l2Src l2Mate) : S.SourceEnds :=
  S.sourceEnds_of_strips (l2_stripEnds S l2OuterS_connected)

theorem l2_chainSource {f : Lambda} (S : Setting 3 2 8 f l2Src l2Mate) : S.ChainSource :=
  S.chainSource_of_ends (by norm_num) (l2_sourceEnds S)

/-- The mate has one occurrence of span `8`. -/
theorem l2_mate_occ_r {f : Lambda} (O : ProfileOcc l2Mate f 8) : O.r ≤ 1 :=
  occ_r_le_one_of_unique (B := pairMark.compose l2OuterM) (a₀ := 3) l2Mate_hv
    (by rw [l2Mate_span]; decide +kernel) O

/-- **`ParentCuts` of the `Setting`.** -/
theorem l2_parentCuts {f : Lambda} (S : Setting 3 2 8 f l2Src l2Mate)
    (hi : ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = 3) : S.ParentCuts := by
  have hr1 := l2_mate_occ_r S.O₂
  have hr : S.O₂.r = 1 := by have := S.O₂.r_pos; omega
  obtain ⟨i, hi1, hi2⟩ := hi
  have hi0 : i = 0 := by omega
  subst hi0
  have he : S.O₂.e 0 = 11 := by rw [S.O₂.e_eq 0 (by omega), hi2]
  refine ⟨by norm_num, by rw [l2Mate_span]; norm_num, ?_, ?_, ?_⟩
  · unfold Bal below; decide +kernel
  · unfold Bal below; decide +kernel
  · rw [hr, Nat.sub_self, he, l2Mate_span]; norm_num

theorem l2_windows :
    ∃ S : Setting 3 2 8 (compProfile l2Mate_comp).schur l2Src l2Mate,
      ∀ k ≤ S.O₂.r, WindowsAgree 3 (S.cellOf k) l2Mate.cells := by
  obtain ⟨S, hi, -⟩ := l2_setting
  exact ⟨S, S.windows_of_ends (l2_parentCuts S hi) (l2_sourceEnds S)⟩

theorem l2_mateWords : ∃ S : Setting 3 2 8 (compProfile l2Mate_comp).schur l2Src l2Mate,
    ∀ i, i < S.O₂.r → ∃ a : ℕ, S.O₂.a (i + 1) = a * 3 ∧
      IsPosComp (profRows l2Mate, profCols l2Mate) (a * 3) (S.O₂.e i) ∧
        MateWindowWords l2Mate 3 (a * 3) (S.O₂.e i) := by
  obtain ⟨S, hW⟩ := l2_windows
  exact ⟨S, fun i hi => by
    obtain ⟨a, ha, -, h⟩ := S.mateWindowWords_of_windows hW (by norm_num) hi
    exact ⟨a, ha, h⟩⟩

/-- The diagram of a positive component depends only on its end points. -/
theorem compProfile_cells_congr {n : ℕ} {P : Profile n} {A B A' B' : ℕ}
    (h : IsPosComp (profRows P, profCols P) A B) (hA : A = A') (hB : B = B')
    (h' : IsPosComp (profRows P, profCols P) A' B') :
    (compProfile h).cells = (compProfile h').cells := by
  subst hA hB; rfl

/-- **`WindowsAgree` for the component `[3, 11]` of the mate.** -/
theorem l2_windowsAgree_comp : WindowsAgree 3 (compProfile l2Mate_comp).cells l2Mate.cells := by
  obtain ⟨S, hi, -⟩ := l2_setting
  have hW := S.windows_of_ends (l2_parentCuts S hi) (l2_sourceEnds S)
  have hr1 := l2_mate_occ_r S.O₂
  have hr : S.O₂.r = 1 := by have := S.O₂.r_pos; omega
  obtain ⟨i, hi1, hi2⟩ := hi
  have hi0 : i = 0 := by omega
  subst hi0
  have he : S.O₂.e 0 = 11 := by rw [S.O₂.e_eq 0 (by omega), hi2]
  have h1 := hW 1 (by omega)
  have hc := S.O₂.flags.comp 0 hi1
  have hcell : S.cellOf 1 = (compProfile hc).cells := by simp only [Setting.cellOf, dif_pos hi1]
  rw [hcell, compProfile_cells_congr hc hi2 he l2Mate_comp] at h1
  exact h1

/-- **The covered heads of the component of two blocks, from `thm:pitch` for it**: `hconc` is the
conclusion of `thm:pitch` (`PitchConclusion`) at the chart of a smaller source child; the windows
come from the `Setting`. -/
theorem l2_coveredHeads_of_pitch {F : Diagram} {χ : Chart}
    (hconc : PitchConclusion F χ 3 (compProfile l2Mate_comp).cells) :
    ∀ j, 1 ≤ j → j ≤ 3 → CoveredHeadAt' l2Mate.cells 3 2 j := by
  intro j hj1 hj3
  have hw := windowsAgree_words l2Mate l2Mate_comp (by norm_num) (by norm_num)
    (by rw [l2Mate_span]; norm_num) l2_windowsAgree_comp
  have h1 : IsPosComp (profRows l2Mate, profCols l2Mate) (1 * 3) 11 := l2Mate_comp
  exact Grid.coveredHeadAt_of_component_pitch l2Mate (a := 1) (l := 2) (p := 3) (w := 2) (b := 11)
    h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by rw [l2Mate_span]; norm_num)
    hconc (fun k hk1 hk2 => by simpa using hw.1 k hk1 hk2)
    (fun k hk1 hk2 => by simpa [l2Mate_span] using hw.2 k hk1 hk2) hj1 hj3

end SkewRestorationClock.Windows
