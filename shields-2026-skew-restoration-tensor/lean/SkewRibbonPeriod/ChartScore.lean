-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/ChartScore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/ChartScore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/ChartScore.lean (dependency closure of the cell admission)
import Mathlib.Order.Basic
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Ring

/-!
# Span of a composition and the source-minimality score

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Introduction" (`sec:introduction`,
`eq:intro-span`, `eq:intro-score`).

A chart of period `p` and overlap span `w` over an outer of `M` diagonals has `p * M + w` diagonals,
and its inner has `p + w`.  The score `(w, p + w)` is ordered lexicographically; at equal overlap
span the score order is the period order.

Sorry-free.
-/

namespace SkewRibbonPeriod

/-- Number of occupied diagonals of a composition with outer span `M`, period `p`, overlap span `w`
(`eq:intro-span`). -/
def composedSpan (p M w : ℕ) : ℕ := p * M + w

/-- Number of occupied diagonals of the marked inner (`eq:intro-span`). -/
def innerSpan (p w : ℕ) : ℕ := p + w

/-- The source-minimality score `(w, p + w)` in the lexicographic order (`eq:intro-score`). -/
def score (p w : ℕ) : ℕ ×ₗ ℕ := toLex (w, innerSpan p w)

theorem composedSpan_one (p w : ℕ) : composedSpan p 1 w = innerSpan p w := by
  simp [composedSpan, innerSpan]

theorem score_lt_iff (p q w v : ℕ) :
    score p w < score q v ↔ w < v ∨ (w = v ∧ p < q) := by
  unfold score innerSpan
  rw [Prod.Lex.lt_iff]
  simp only [ofLex_toLex]
  constructor
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · subst h
      exact Or.inr ⟨rfl, by omega⟩
  · rintro (h | ⟨h, h'⟩)
    · exact Or.inl h
    · subst h
      exact Or.inr ⟨rfl, by omega⟩

/-- At a common overlap span, a smaller period is exactly a smaller score. -/
theorem score_lt_iff_period_lt (p q w : ℕ) : score p w < score q w ↔ p < q := by
  rw [score_lt_iff]
  omega

/-- A smaller overlap span wins regardless of period. -/
theorem score_lt_of_span_lt {p q w v : ℕ} (h : w < v) : score p w < score q v :=
  (score_lt_iff p q w v).2 (Or.inl h)

end SkewRibbonPeriod
