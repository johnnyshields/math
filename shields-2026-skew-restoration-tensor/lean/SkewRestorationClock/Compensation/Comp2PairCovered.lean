/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairCovered.lean (spanning ribbon head inclusions: clock import closure)
import SkewRestorationClock.Compensation.Comp2ComponentWindows
import SkewRestorationClock.Cell.Pair20

/-!
# The covered heads of the `N = 20` mate

`lem:windows`, `lem:private-return`: the mate `pairMate` (`p = 3`, `w = 2`, span `20 = 6 p + 2`)
has exactly two large intervals, the positive components `[6, 11]` and `[12, 17]` of its flags
(`pairMate_comp1`, `pairMate_comp2`), each of span `5 = p + w`, i.e. `l = 1`, opening at the grid
positions `2 p` and `4 p`.

* `pairMate_wordX_eq`, `pairMate_wordY_eq`: the words of the mate at the positions `1, …, 19`
  from its flags.
* `pairMate_coveredHeadAt_two`, `pairMate_coveredHeadAt_four`: `CoveredHeadAt' pairMate.cells 3 2 j`
  for the heads `j ∈ {2, 3}` and `j ∈ {4, 5}`, with no hypothesis: the end windows agree and the
  support inclusion `Cell.TerminalInInitial 3 2` holds for both components, as finite checks on
  the flags.
* `pairMate_coveredHalf`: the covered half of `NonribbonHeadLayout` at the mate `pairMate.cells`,
  for the family of intervals `large a l ↔ (a = 2 ∨ a = 4) ∧ l = 1`.

The head `j = 1` lies in no interval (the free head).  Each interval has `l = 1`, so no head is
strictly between the end heads of a component here.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Cell

theorem pairMate_wordX_eq {m : ℕ} (h1 : 1 ≤ m) (h2 : m < 20) :
    wordX pairMate.cells m = if m ∈ profRows pairMate then 1 else 0 := by
  rw [wordX_cells_of_rowAt pairMate h1 (by rw [pairMate_span]; exact h2)]
  have e : RowAt pairMate m ↔ m ∈ profRows pairMate := (mem_profRows_iff pairMate m).symm
  by_cases hm : m ∈ profRows pairMate
  · simp [hm, e.2 hm]
  · have hn : ¬ RowAt pairMate m := fun x => hm (e.1 x)
    simp [hm, hn]

theorem pairMate_wordY_eq {m : ℕ} (h1 : 1 ≤ m) :
    wordY pairMate.cells m = if m ∈ profCols pairMate then 1 else 0 := by
  rw [wordY_cells_of_colAt pairMate h1]
  have e : ColAt pairMate m ↔ m ∈ profCols pairMate := (mem_profCols_iff pairMate m).symm
  by_cases hm : m ∈ profCols pairMate
  · simp [hm, e.2 hm]
  · have hn : ¬ ColAt pairMate m := fun x => hm (e.1 x)
    simp [hm, hn]

/-- The end windows and the support inclusion of the components `[6, 11]` and `[12, 17]` are
finite checks on the flags. -/
theorem pairMate_words_checks :
    (∀ k, 1 ≤ k → k < 3 →
      wordX pairMate.cells (6 + k) = wordX pairMate.cells k ∧
        wordY pairMate.cells (6 + k) = wordY pairMate.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX pairMate.cells (11 - k) = wordX pairMate.cells (20 - k) ∧
        wordY pairMate.cells (11 - k) = wordY pairMate.cells (20 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 2 →
      support (wordX pairMate.cells) (wordY pairMate.cells) ℓ (6 + (3 + r)) = 1 →
        support (wordX pairMate.cells) (wordY pairMate.cells) ℓ (6 + r) = 1) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX pairMate.cells (12 + k) = wordX pairMate.cells k ∧
        wordY pairMate.cells (12 + k) = wordY pairMate.cells k) ∧
    (∀ k, 1 ≤ k → k < 3 →
      wordX pairMate.cells (17 - k) = wordX pairMate.cells (20 - k) ∧
        wordY pairMate.cells (17 - k) = wordY pairMate.cells (20 - k)) ∧
    (∀ (ℓ : Label) r, r ≤ 2 →
      support (wordX pairMate.cells) (wordY pairMate.cells) ℓ (12 + (3 + r)) = 1 →
        support (wordX pairMate.cells) (wordY pairMate.cells) ℓ (12 + r) = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [pairMate_wordX_eq, pairMate_wordY_eq, pairMate_rows,
        pairMate_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [pairMate_wordX_eq, pairMate_wordY_eq, pairMate_rows,
        pairMate_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, pairMate_wordX_eq, pairMate_wordY_eq, pairMate_rows,
        pairMate_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [pairMate_wordX_eq, pairMate_wordY_eq, pairMate_rows,
        pairMate_cols] <;> decide
  · intro k h1 h2
    interval_cases k <;>
      simp (disch := omega) only [pairMate_wordX_eq, pairMate_wordY_eq, pairMate_rows,
        pairMate_cols] <;> decide
  · intro ℓ r hr
    interval_cases r <;> cases ℓ <;>
      simp (disch := omega) only [support, pairMate_wordX_eq, pairMate_wordY_eq, pairMate_rows,
        pairMate_cols] <;> decide

/-- **The covered heads `2, 3` of the mate `pairMate`** (`p = 3`, `w = 2`): the component
`[6, 11]`. -/
theorem pairMate_coveredHeadAt_two {j : ℕ} (h1 : 2 ≤ j) (h2 : j ≤ 3) :
    CoveredHeadAt' pairMate.cells 3 2 j := by
  obtain ⟨hF, hL, hT, -⟩ := pairMate_words_checks
  have hpP : 3 ≤ Prof.span pairMate := by rw [pairMate_span]; omega
  exact coveredHeadAt_of_mate_words pairMate (a := 2) (p := 3) (w := 2) (b := 11)
    pairMate_comp1 (by norm_num) hpP hF (by rw [pairMate_span]; exact hL) hT h1 h2

/-- **The covered heads `4, 5` of the mate `pairMate`**: the component `[12, 17]`. -/
theorem pairMate_coveredHeadAt_four {j : ℕ} (h1 : 4 ≤ j) (h2 : j ≤ 5) :
    CoveredHeadAt' pairMate.cells 3 2 j := by
  obtain ⟨-, -, -, hF, hL, hT⟩ := pairMate_words_checks
  have hpP : 3 ≤ Prof.span pairMate := by rw [pairMate_span]; omega
  exact coveredHeadAt_of_mate_words pairMate (a := 4) (p := 3) (w := 2) (b := 17)
    pairMate_comp2 (by norm_num) hpP hF (by rw [pairMate_span]; exact hL) hT h1 h2

/-- **The covered half of `NonribbonHeadLayout` at the mate `pairMate.cells`**: for the family of
intervals `large a l ↔ (a = 2 ∨ a = 4) ∧ l = 1` (the positive components `[6, 11]` and `[12, 17]`,
the only ones of span `5`), every head `j ∈ [a, a + l]` is covered. -/
theorem pairMate_coveredHalf :
    ∃ large : ℕ → ℕ → Prop, (∀ a l, large a l → (a = 2 ∨ a = 4) ∧ l = 1) ∧
      ∀ a l, large a l → ∀ j, a ≤ j → j ≤ a + l → CoveredHeadAt' pairMate.cells 3 2 j := by
  refine ⟨fun a l => (a = 2 ∨ a = 4) ∧ l = 1, fun a l h => h, ?_⟩
  rintro a l ⟨ha | ha, rfl⟩ j h1 h2 <;> subst ha
  · exact pairMate_coveredHeadAt_two h1 h2
  · exact pairMate_coveredHeadAt_four h1 h2

end SkewRestorationClock.Ribbon
