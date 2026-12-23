/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinL2Pitch.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Windows.BordersWinL2Windows
import SkewRestorationClock.Compensation.Comp2FlagLayout

/-!
# The component of two blocks has at most two varying residues

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, `lem:private-return`) and `thm:pitch`, at the component `[3, 11]` of the mate
`l2Mate` (`p = 3`, `w = 2`, `l = 2`).

The words of the diagram of the component at `1 ≤ k ≤ 8` are those of the mate at `3 + k`
(`wordsComp_eq`), read on the flags (`wordX_flags`, `wordY_flags`); `l2_varies_le_two` evaluates the
labeled residues modulo `3` that vary on them by `decide`.  This is what `thm:pitch` gives for the
component in the induction (`varies_le_two_of_pitchConclusion`), so `l2_coveredHeads` has no
induction hypothesis: `CoveredHeadAt'` at the heads `1, 2, 3` of the component of two blocks.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

/-- `Varies` depends only on the values of the words on `[0, N]`. -/
theorem varies_congr {N p : ℕ} {X Y X' Y' : ℕ → ℤ} (hX : ∀ k, k ≤ N → X k = X' k)
    (hY : ∀ k, k ≤ N → Y k = Y' k) (ℓ : Label) (r : ℕ) :
    Varies N p X Y ℓ r ↔ Varies N p X' Y' ℓ r := by
  have hw : ∀ k, k ≤ N → word X Y ℓ k = word X' Y' ℓ k := fun k hk => by
    cases ℓ
    · exact hX k hk
    · exact hY k hk
  unfold Varies
  refine exists_congr fun i => and_congr_right fun hi => exists_congr fun j =>
    and_congr_right fun hj => and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [hw i (by have := Finset.mem_range.1 hi; omega), hw j (by have := Finset.mem_range.1 hj; omega)]

/-- The words of the component `[3, 11]` on the flags of the mate. -/
def l2Xf (k : ℕ) : ℤ := if k = 0 then 0 else if (3 + k) ∈ ({2, 5, 6, 8, 9, 11, 12, 14, 15} : Finset ℕ) then 1 else 0

def l2Yf (k : ℕ) : ℤ := if k = 0 then 1 else if (3 + k) ∈ ({1, 3, 4, 6, 7, 9, 12, 13, 15} : Finset ℕ) then 1 else 0

theorem l2_comp_words (k : ℕ) (hk : k ≤ 8) :
    wordX (compProfile l2Mate_comp).cells k = l2Xf k ∧
      wordY (compProfile l2Mate_comp).cells k = l2Yf k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [l2Xf, l2Yf, wordX_zero, wordY_zero]
  · have h := wordsComp_eq l2Mate l2Mate_comp hk1 (by omega)
    have hs : 3 + k < Prof.span l2Mate := by rw [l2Mate_span]; omega
    obtain ⟨hX, hY⟩ := h
    rw [hX, hY, wordX_flags l2Mate (by omega) hs, wordY_flags l2Mate (by omega) hs,
      l2Mate_rows, l2Mate_cols]
    simp [l2Xf, l2Yf, show k ≠ 0 by omega]

theorem l2_varies_le_two : (diagramVariesSet (compProfile l2Mate_comp).cells 3).card ≤ 2 := by
  have hspan : span (compProfile l2Mate_comp).cells = 8 := by
    rw [Prof.span_cells]; exact (span_compProfile l2Mate_comp)
  have e : diagramVariesSet (compProfile l2Mate_comp).cells 3 = variesSet 8 3 l2Xf l2Yf := by
    unfold diagramVariesSet variesSet
    rw [hspan]
    refine Finset.filter_congr fun a _ => varies_congr (fun k hk => (l2_comp_words k hk).1)
      (fun k hk => (l2_comp_words k hk).2) a.1 a.2
  rw [e]
  decide +kernel

/-- **`CoveredHeadAt'` at the heads `1, 2, 3` of the component of two blocks of the mate**, with no
induction hypothesis: the windows from the `Setting` of the pair and the two varying residues by
`l2_varies_le_two`. -/
theorem l2_coveredHeads : ∀ j, 1 ≤ j → j ≤ 3 → CoveredHeadAt' l2Mate.cells 3 2 j := by
  intro j hj1 hj3
  have h1 : IsPosComp (profRows l2Mate, profCols l2Mate) (1 * 3) 11 := l2Mate_comp
  exact coveredHeadAt_of_component_varies l2Mate (a := 1) (l := 2) (p := 3) (w := 2) (b := 11)
    h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (isConnectedSkew_compProfile _)
    l2_varies_le_two l2_windowsAgree_comp hj1 hj3

/-- **The head layout of the mate** (`HeadLayoutG`, the body of `NonribbonHeadLayout`): the one
large interval `[3, 11]` (`a = 1`, `l = 2`) covers the heads `1, 2, 3`; the remaining head `4` lies
between its caps (`FlagFreeG` by `decide +kernel`). -/
theorem l2_headLayout : HeadLayoutG l2Mate.cells 3 2 5 := by
  refine ⟨fun a l => a = 1 ∧ l = 2, ?_, ?_⟩
  · rintro a l ⟨rfl, rfl⟩ j h1 h2
    exact l2_coveredHeads j h1 h2
  · intro j hj1 hjM hno r PH v hH hw0 hws hbm
    have hfree : FlagFreeG 3 2 5 (profRows l2Mate) (profCols l2Mate) j := by
      have key : ∀ j < 5, 1 ≤ j → (¬ (1 ≤ j ∧ j ≤ 1 + 2)) →
          FlagFreeG 3 2 5 (profRows l2Mate) (profCols l2Mate) j := by
        rw [l2Mate_rows, l2Mate_cols]; decide +kernel
      exact key j hjM hj1 (fun h => hno 1 2 ⟨rfl, rfl⟩ h)
    exact firstHeadBetween_of_flagsG (by norm_num) l2Mate (by rw [l2Mate_span]) hj1 hjM hfree PH v
      hH hw0 hws hbm

/-- **The body of `NonribbonHeadLayout` at the source chart `(l2OuterS, pairMark)`** of the pair,
`H = l2Mate.cells`: the first instance with a large component of two blocks. -/
theorem l2_body : ∃ (F : Diagram) (χ : Chart), IsProperLegalOfPitch χ 3 ∧ χ.IsChartOf F ∧
    ¬ IsRibbon χ.D ∧ IsConnectedSkew l2Mate.cells ∧ cellSchur l2Mate.cells = cellSchur F ∧
    HeadLayoutG l2Mate.cells 3 χ.ω.width (span χ.D) :=
  pairBody l2Src l2Mate pairMark_legal pairMark_period l2OuterS_connected
    (by decide +kernel) (by decide +kernel) l2OuterS_nonribbon l2Src_hv l2Schur.symm
    (by rw [pairMark_width, l2OuterS_span]; exact l2_headLayout)

end SkewRestorationClock.Windows
