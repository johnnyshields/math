/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.AdmCompOne
import SkewRestorationClock.Cell.PropAdmissionInd

/-!
# `PropAdmission` when the first or last head of the mate starts a cell, with no word comparison

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`prop:admission`).

`propAdmission_at_one` is `propAdmission_at` with the word hypothesis (`WordsFL`, the first and last `w + 1`
words of the source and of the mate) replaced by `hfirst`: a large component of the mate starts at the
first grid position or ends at the last.  Its inputs are the chart source, the Schur mate and the cell
setting; it holds without the identification of the end windows of the mate with those of the inner `E`
or `E*`, so it applies where `ClassifyAtSpan` and `MateMarkChoice` fail.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- **`PropAdmission` at one chart when the first or last head of the mate starts a cell.** -/
theorem propAdmission_at_one {F : Diagram} {χ : Chart} {p : ℕ} (hχp : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hpos : 0 < χ.ω.width) {m : ℕ} {P₁ P₂ : Profile (m + 1)} {u : ℤ × ℤ}
    (hFu : F = translate u P₁.cells) (hS : P₂.schur = P₁.schur)
    (hlarge : ∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      B - A = p + χ.ω.width)
    (hfirst : (∃ l, LargeComp P₂ p χ.ω.width 1 l) ∨
      ∃ a l, LargeComp P₂ p χ.ω.width a l ∧ a + l = span χ.D - 1)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (S : Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ S.O₂.r) : AdmitsLegalMark p χ.ω.width (S.cellOf k) := by
  classical
  obtain ⟨hχ, hper⟩ := hχp
  have hS' : P₁.schur = P₂.schur := hS.symm
  have hch : χ.IsChartOf P₁.cells := isChartOf_cells hF P₁ u hFu
  have hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A →
      B = A + (p + χ.ω.width) := fun A B h hl' => by
    have := hlarge A B h hl'; have := h.1; omega
  have hsB : B - A = p + χ.ω.width := hlarge A B h0 hl
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hi : i < S.O₂.r := by omega
  have hKc := S.O₂.flags.comp i hi
  have hKe : S.O₂.e i = S.O₂.a (i + 1) + (B - A) := S.O₂.e_eq i hi
  have hKcell : S.cellOf (i + 1) = (compProfile hKc).cells := by
    simp only [Setting.cellOf, dif_pos hi]
  rw [hKcell]
  have hKl : p ≤ S.O₂.e i - S.O₂.a (i + 1) := by omega
  by_cases hKk : 1 ≤ (compSet (profCols P₂) (S.O₂.a (i + 1)) (S.O₂.e i)).card - 1
  swap
  · have hz : (compSet (profCols P₂) (S.O₂.a (i + 1)) (S.O₂.e i)).card - 1 = 0 := by omega
    have key : ∀ (s : ℕ), s = p + χ.ω.width →
        ∀ (S' : Setting p χ.ω.width s (compProfile h0).schur P₁ P₂) (i : ℕ) (hi : i < S'.O₂.r),
        (compSet (profCols P₂) (S'.O₂.a (i + 1)) (S'.O₂.e i)).card - 1 = 0 →
        AdmitsLegalMark p χ.ω.width (compProfile (S'.O₂.flags.comp i hi)).cells := by
      intro s hs S' i hi hz'
      subst hs
      exact admits_row_cell hχ hper rfl hch S' hi hz'
    exact key (B - A) hsB S i hi hz
  exact admits_comp_of_chart_one hχ hper rfl rfl hch hS' hpos hcells hfirst hKc hKl hKk

end SkewRestorationClock.Cell
