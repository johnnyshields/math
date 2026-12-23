/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPairN20.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsGrid

/-!
# The `N = 20` source and mate as composites of one legal mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`).

The mark `pairMark` (inner `(3,2,2)/(1)` of six cells, `W = {(2,0), (2,1)}`, `v = (-2,1)`, case
`b`) is legal of period `3` and width `2`.  Its composites with the outers
`srcOuter = (3,3,3,2)/(2,1)` and `matOuter = (3,3,2,1)/(1)` (span `6`) have span `20` and the
closed words with the supports
* source: columns `{0,1,3,4,6,9,10,12,15,18}`, rows `{2,5,6,8,11,12,14,17,18,20}`;
* mate: columns `{0,1,3,6,7,9,12,13,15,18}`, rows `{2,5,8,9,11,14,15,17,18,20}`

(`src_words`, `mat_words`); `GridBase` holds for both (`src_gridBase`, `mat_gridBase`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words

/-- The legal mark of period `3` and width `2` behind the `N = 20` pair. -/
def pairMark : MarkedInner where
  E := skewOf [3, 2, 2] [1]
  W := {(2, 0), (2, 1)}
  v := (-2, 1)
  case := .b

/-- The outer of the source. -/
def srcOuter : Diagram := skewOf [3, 3, 3, 2] [2, 1]

/-- The outer of the mate. -/
def matOuter : Diagram := skewOf [3, 3, 2, 1] [1]

theorem pairMark_legal : pairMark.IsLegal := by decide +kernel
theorem pairMark_period : pairMark.period = ((3 : ℕ) : ℤ) := by decide +kernel
theorem pairMark_width : pairMark.width = 2 := by decide +kernel
theorem srcOuter_connected : IsConnectedSkew srcOuter := by decide +kernel
theorem matOuter_connected : IsConnectedSkew matOuter := by decide +kernel
theorem srcOuter_span : span srcOuter = 6 := by decide +kernel
theorem matOuter_span : span matOuter = 6 := by decide +kernel

/-- The closed word of the source composite. -/
theorem src_words : span (pairMark.compose srcOuter) = 20 ∧
    (∀ k ≤ 20, (wordX (pairMark.compose srcOuter) k = 1 ↔
      k ∈ ({2, 5, 6, 8, 11, 12, 14, 17, 18, 20} : Finset ℕ))) ∧
    (∀ k ≤ 20, (wordY (pairMark.compose srcOuter) k = 1 ↔
      k ∈ ({0, 1, 3, 4, 6, 9, 10, 12, 15, 18} : Finset ℕ))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The closed word of the mate composite. -/
theorem mat_words : span (pairMark.compose matOuter) = 20 ∧
    (∀ k ≤ 20, (wordX (pairMark.compose matOuter) k = 1 ↔
      k ∈ ({2, 5, 8, 9, 11, 14, 15, 17, 18, 20} : Finset ℕ))) ∧
    (∀ k ≤ 20, (wordY (pairMark.compose matOuter) k = 1 ↔
      k ∈ ({0, 1, 3, 6, 7, 9, 12, 13, 15, 18} : Finset ℕ))) := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- `GridBase` of the source composite. -/
theorem src_gridBase : GridBase (pairMark.compose srcOuter) 3 pairMark.width 6 := by
  intro k hk1 hk2 hk3
  rw [pairMark_width]
  have key : ∀ k < 18, 3 ≤ k → heightB (pairMark.compose srcOuter) k = 1 → k % 3 = 2 := by
    decide +kernel
  exact Or.inl (key k hk2 hk1 hk3)

/-- `GridBase` of the mate composite. -/
theorem mat_gridBase : GridBase (pairMark.compose matOuter) 3 pairMark.width 6 := by
  intro k hk1 hk2 hk3
  rw [pairMark_width]
  have key : ∀ k < 18, 3 ≤ k → heightB (pairMark.compose matOuter) k = 1 → k % 3 = 2 := by
    decide +kernel
  exact Or.inl (key k hk2 hk1 hk3)

end SkewRestorationClock.Strip
