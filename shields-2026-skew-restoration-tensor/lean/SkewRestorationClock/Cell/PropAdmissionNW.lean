/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PropAdmissionNW.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmCompNW
import SkewRestorationClock.Cell.PropAdmissionInd

/-!
# `PropAdmission` with no comparison of the first and last words of the source and of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`prop:admission`).

`propAdmission_at_nw`, `propAdmission_nw`: `PropAdmission` from the cell setting and the totals of the mate
(`CellTotalsNW`) alone; no `WordsFL`, `FirstWords`, `HiniBlocks`, `ClassifyAtSpan` or `MateMarkChoice`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- **`PropAdmission` at one chart, with no comparison of source and mate words.** -/
theorem propAdmission_at_nw {F : Diagram} {χ : Chart} {p : ℕ} (hχp : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) (hpos : 0 < χ.ω.width) {m : ℕ} {P₁ P₂ : Profile (m + 1)} {u : ℤ × ℤ}
    (hFu : F = translate u P₁.cells) (hS : P₂.schur = P₁.schur)
    (hlarge : ∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      B - A = p + χ.ω.width)
    (hT : TotalsBundle P₁ P₂ (span_eq_of_schur_eq' P₂ P₁ hS) p χ.ω.width)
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
  exact admits_comp_of_chart_nw hχ hper rfl rfl hch hS' hpos hcells hT hKc hKl hKk

/-- **The totals of the mate in the cell setting** (the input of the unique-end counting, premised inside
`MateTotals`/`MateTotalsUnit`): `TotalsBundle` for a chart source and a Schur mate; not derived here. -/
def CellTotalsNW : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    0 < χ.ω.width → ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u : ℤ × ℤ),
      F = translate u P₁.cells → ∀ (hS : P₂.schur = P₁.schur),
      (∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
        B - A = p + χ.ω.width) →
      TotalsBundle P₁ P₂ (span_eq_of_schur_eq' P₂ P₁ hS) p χ.ω.width

/-- **`PropAdmission` with no comparison of the words of the source and of the mate.** -/
theorem propAdmission_nw (hT : CellTotalsNW) : Grid.PropAdmission := by
  intro F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2
  exact propAdmission_at_nw hχp hF hpos hFu hS hlarge
    (hT F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge) h0 hl S k hk1 hk2

/-- `PropAdmissionInd` with no comparison of words. -/
theorem propAdmissionInd_nw (hT : CellTotalsNW) : PropAdmissionInd :=
  fun _ _ F χ p hχp hF _ hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2 =>
    propAdmission_nw hT F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2

/-- **`NonribbonPrivate` with no comparison of the words of the source and of the mate.** -/
theorem nonribbonPrivate_nw (hT : CellTotalsNW) : Ribbon.NonribbonPrivate :=
  nonribbonPrivate_of_propAdmissionInd (propAdmissionInd_nw hT)

end SkewRestorationClock.Cell
