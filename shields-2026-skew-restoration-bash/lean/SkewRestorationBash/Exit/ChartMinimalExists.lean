/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryWitnesses

/-!
# A source-minimal chart exists whenever a proper legal chart does

The score `(width, span E)` of a chart is a pair of naturals in the lexicographic order, which is
well founded; a proper legal chart of `F` of least score is source-minimal.
-/

namespace SkewRestorationBash

open SkewGluing

/-- **Source-minimal charts exist.**  If `F` has a proper legal chart, it has a source-minimal one.
Nothing is asserted about the shape of the minimal chart (its mark, its phases or its outer);
only its score is least. -/
theorem exists_isSourceMinimal_of_chart {F : Diagram}
    (h : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F) : ∃ χ : Chart, χ.IsSourceMinimal F := by
  obtain ⟨χ₀, h₀⟩ := h
  let S : Set (ℕ ×ₗ ℕ) := {s | ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.score = s}
  obtain ⟨m, ⟨χ, hχp, hχc, hχs⟩, hmin⟩ :=
    WellFounded.has_min wellFounded_lt S ⟨_, χ₀, h₀.1, h₀.2, rfl⟩
  exact ⟨χ, hχp, hχc, fun χ' hp hc => by
    rw [hχs]; exact not_lt.mp (hmin _ ⟨χ', hp, hc, rfl⟩)⟩

/-- The chart figure of the paper: the domino with the mark `chartFigureInner` is a proper legal
chart of its composite. -/
theorem chartFigure_proper_legal :
    ({ D := domino, ω := chartFigureInner } : Chart).IsProperLegal := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- Hence the composite of the chart figure has a source-minimal chart. -/
example : ∃ χ : Chart, χ.IsSourceMinimal (MarkedInner.compose domino chartFigureInner) :=
  exists_isSourceMinimal_of_chart ⟨_, chartFigure_proper_legal, 0, by
    simp [Chart.parent, SkewGluing.translate_zero]⟩

end SkewRestorationBash
