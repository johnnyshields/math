/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinL2Pitch

/-!
# The half-turned mate of the pair with a component of two blocks

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`) and `lem:private-return`: the second reading of the mate `l2Mate` (`p = 3`, `w = 2`,
`M = 5`), whose large component is `[6, 14]` (`a = 2`, `l = 2`).

The flags of `l2Mate.rotate` are those of `profRows_rotate`, `profCols_rotate`.  The word conditions
`hF`, `hL` of the component are decided on the flags (`l2R_hF`, `l2R_hL`); they give `WindowsAgree`
(`windowsAgree_of_mate_words`).  `l2R_varies_le_two` counts the varying residues modulo `3` of its
words read on the flags; `l2R_coveredHeads` is `CoveredHeadAt'` at the heads `2, 3, 4`;
`l2_rotate_headLayout` is `HeadLayoutG` of the half-turn, with the free head `1` decided on the flags.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

theorem l2R_span : Prof.span l2Mate.rotate = 17 := by
  rw [Domino.span_rotate_eq (P := l2Mate), l2Mate_span]

theorem l2R_rows : profRows l2Mate.rotate = {2, 4, 5, 8, 10, 11, 13, 14, 16} := by
  rw [profRows_rotate, l2Mate_cols, l2Mate_span]; decide +kernel

theorem l2R_cols : profCols l2Mate.rotate = {2, 3, 5, 6, 8, 9, 11, 12, 15} := by
  rw [profCols_rotate, l2Mate_rows, l2Mate_span]; decide +kernel

theorem l2R_comp : IsPosComp (profRows l2Mate.rotate, profCols l2Mate.rotate) 6 14 := by
  rw [l2R_rows, l2R_cols, isPosComp_iff_bdd]; decide +kernel

theorem l2R_hF : ∀ k, 1 ≤ k → k < 3 →
    wordX l2Mate.rotate.cells (2 * 3 + k) = wordX l2Mate.rotate.cells k ∧
      wordY l2Mate.rotate.cells (2 * 3 + k) = wordY l2Mate.rotate.cells k := by
  intro k hk1 hk2
  have e : ∀ k < 3, 1 ≤ k → ((6 + k ∈ profRows l2Mate.rotate ↔ k ∈ profRows l2Mate.rotate) ∧
      (6 + k ∈ profCols l2Mate.rotate ↔ k ∈ profCols l2Mate.rotate)) := by
    rw [l2R_rows, l2R_cols]; decide +kernel
  have hs := l2R_span
  have := e k hk2 hk1
  rw [show 2 * 3 + k = 6 + k by ring, wordX_flags l2Mate.rotate (by omega) (by omega),
    wordX_flags l2Mate.rotate (by omega) (by omega), wordY_flags l2Mate.rotate (by omega) (by omega),
    wordY_flags l2Mate.rotate (by omega) (by omega)]
  exact ⟨by rw [if_congr this.1 rfl rfl], by rw [if_congr this.2 rfl rfl]⟩

theorem l2R_hL : ∀ k, 1 ≤ k → k < 3 →
    wordX l2Mate.rotate.cells (14 - k) = wordX l2Mate.rotate.cells (Prof.span l2Mate.rotate - k) ∧
      wordY l2Mate.rotate.cells (14 - k) = wordY l2Mate.rotate.cells (Prof.span l2Mate.rotate - k) := by
  intro k hk1 hk2
  have e : ∀ k < 3, 1 ≤ k → ((14 - k ∈ profRows l2Mate.rotate ↔ 17 - k ∈ profRows l2Mate.rotate) ∧
      (14 - k ∈ profCols l2Mate.rotate ↔ 17 - k ∈ profCols l2Mate.rotate)) := by
    rw [l2R_rows, l2R_cols]; decide +kernel
  have hs := l2R_span
  have := e k hk2 hk1
  rw [hs, wordX_flags l2Mate.rotate (by omega) (by omega),
    wordX_flags l2Mate.rotate (by omega) (by omega), wordY_flags l2Mate.rotate (by omega) (by omega),
    wordY_flags l2Mate.rotate (by omega) (by omega)]
  exact ⟨by rw [if_congr this.1 rfl rfl], by rw [if_congr this.2 rfl rfl]⟩

theorem l2R_windowsAgree : WindowsAgree 3 (compProfile l2R_comp).cells l2Mate.rotate.cells :=
  windowsAgree_of_mate_words l2Mate.rotate l2R_comp (by norm_num) (by rw [l2R_span]; norm_num)
    (fun k hk1 hk2 => by simpa using l2R_hF k hk1 hk2) (fun k hk1 hk2 => l2R_hL k hk1 hk2)

/-- The words of the component `[6, 14]` read on the flags of the half-turn. -/
def l2Rxf (k : ℕ) : ℤ :=
  if k = 0 then 0 else if (6 + k) ∈ ({2, 4, 5, 8, 10, 11, 13, 14, 16} : Finset ℕ) then 1 else 0

def l2Ryf (k : ℕ) : ℤ :=
  if k = 0 then 1 else if (6 + k) ∈ ({2, 3, 5, 6, 8, 9, 11, 12, 15} : Finset ℕ) then 1 else 0

theorem l2R_comp_words (k : ℕ) (hk : k ≤ 8) :
    wordX (compProfile l2R_comp).cells k = l2Rxf k ∧
      wordY (compProfile l2R_comp).cells k = l2Ryf k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [l2Rxf, l2Ryf, wordX_zero, wordY_zero]
  · obtain ⟨hX, hY⟩ := wordsComp_eq l2Mate.rotate l2R_comp hk1 (by omega)
    have hs : 6 + k < Prof.span l2Mate.rotate := by rw [l2R_span]; omega
    rw [hX, hY, wordX_flags l2Mate.rotate (by omega) hs, wordY_flags l2Mate.rotate (by omega) hs,
      l2R_rows, l2R_cols]
    simp [l2Rxf, l2Ryf, show k ≠ 0 by omega]

theorem l2R_varies_le_two :
    (diagramVariesSet (compProfile l2R_comp).cells 3).card ≤ 2 := by
  have hspan : span (compProfile l2R_comp).cells = 8 := by
    rw [Prof.span_cells]; exact (span_compProfile l2R_comp)
  have e : diagramVariesSet (compProfile l2R_comp).cells 3 = variesSet 8 3 l2Rxf l2Ryf := by
    unfold diagramVariesSet variesSet
    rw [hspan]
    refine Finset.filter_congr fun a _ => varies_congr (fun k hk => (l2R_comp_words k hk).1)
      (fun k hk => (l2R_comp_words k hk).2) a.1 a.2
  rw [e]
  decide +kernel

/-- **`CoveredHeadAt'` at the heads `2, 3, 4` of the half-turned mate.** -/
theorem l2R_coveredHeads : ∀ j, 2 ≤ j → j ≤ 4 → CoveredHeadAt' l2Mate.rotate.cells 3 2 j := by
  intro j hj1 hj3
  have h1 : IsPosComp (profRows l2Mate.rotate, profCols l2Mate.rotate) (2 * 3) 14 := l2R_comp
  exact coveredHeadAt_of_component_varies l2Mate.rotate (a := 2) (l := 2) (p := 3) (w := 2)
    (b := 14) h1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (isConnectedSkew_compProfile _) l2R_varies_le_two l2R_windowsAgree hj1 hj3

/-- **The head layout of the half-turned mate.** -/
theorem l2_rotate_headLayout : HeadLayoutG l2Mate.rotate.cells 3 2 5 := by
  refine ⟨fun a l => a = 2 ∧ l = 2, ?_, ?_⟩
  · rintro a l ⟨rfl, rfl⟩ j h1 h2
    exact l2R_coveredHeads j h1 h2
  · intro j hj1 hjM hno r PH v hH hw0 hws hbm
    have hfree : FlagFreeG 3 2 5 (profRows l2Mate.rotate) (profCols l2Mate.rotate) j := by
      have key : ∀ j < 5, 1 ≤ j → (¬ (2 ≤ j ∧ j ≤ 2 + 2)) →
          FlagFreeG 3 2 5 (profRows l2Mate.rotate) (profCols l2Mate.rotate) j := by
        rw [l2R_rows, l2R_cols]; decide +kernel
      exact key j hjM hj1 (fun h => hno 2 2 ⟨rfl, rfl⟩ h)
    exact firstHeadBetween_of_flagsG (by norm_num) l2Mate.rotate (by rw [l2R_span]) hj1 hjM hfree PH
      v hH hw0 hws hbm

end SkewRestorationClock.Windows
