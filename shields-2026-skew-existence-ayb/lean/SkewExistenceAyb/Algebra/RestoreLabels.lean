/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Oriented

/-!
# Restoring labels

`prop:restore-labels`.  As the paper's proof records, the conclusion follows from
`thm:first-mark` at the span, and neither the hypothesis on the erasures nor the one on the colors
is used.  The statement here is therefore conditional on `FirstMarkAt N`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words

/-- **`prop:restore-labels`**, from `thm:first-mark` at span `N`: a nonrotation coequal pair has
a member with a proper chart. -/
theorem exists_chart_of_firstMarkAt {N : ℕ} (h : FirstMarkAt N) (F G : Diagram)
    (hFG : IsNonrotationPair F G) (hN : span F = N) :
    ∃ χ : Chart, χ.IsProperLegal ∧ (χ.IsChartOf F ∨ χ.IsChartOf G) := by
  obtain ⟨χ, h1, h2⟩ := h F G hFG hN
  exact ⟨χ, h1, Or.inl h2⟩

end SkewExistenceAyb
