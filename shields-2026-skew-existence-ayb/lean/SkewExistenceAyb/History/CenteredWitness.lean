/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Classification.TwoCorners
import SkewExistenceAyb.Boundary.Words

/-!
# The item words of an instance of the centered case

The diagrams `4321/11` and `4321/2` are connected of span `7`, have the words of the centered
item of an instance of `subsec:lag-row` at `N = 15`, and the first has a proper legal chart of
period `2`.  These are the decidable hypotheses on the item pair.
-/

namespace SkewExistenceAyb.History

open SkewGluing SkewRestorationClock.Words

/-- The item of the word `F`: `4321/11`. -/
def itemD : Diagram := skewOf [4, 3, 2, 1] [1, 1]

/-- The item of the word `G`: `4321/2`. -/
def itemD' : Diagram := skewOf [4, 3, 2, 1] [2]

theorem item_facts : IsConnectedSkew itemD ∧ IsConnectedSkew itemD' ∧ span itemD = 7 ∧
    span itemD' = 7 := by decide +kernel

theorem item_words :
    (∀ k < 8, wordY itemD k = if k ∈ [0, 1, 3, 4] then 1 else 0) ∧
      (∀ k < 8, wordX itemD k = if k ∈ [1, 3, 5, 7] then 1 else 0) ∧
      (∀ k < 8, wordY itemD' k = if k ∈ [0, 1, 2, 5] then 1 else 0) ∧
      (∀ k < 8, wordX itemD' k = if k ∈ [1, 3, 5, 7] then 1 else 0) := by decide +kernel

/-- The chart of `4321/11`. -/
def itemChart : Chart :=
  ⟨skewOf [2, 2] [1], ⟨skewOf [2, 1] [], {(1, 0)}, (-1, 1), .d⟩⟩

theorem itemChart_isProperLegal : itemChart.IsProperLegal := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem itemChart_isChartOf : itemChart.IsChartOf itemD ∧ itemChart.period = 2 := by
  refine ⟨⟨(1, 1), ?_⟩, ?_⟩ <;> decide +kernel

end SkewExistenceAyb.History
