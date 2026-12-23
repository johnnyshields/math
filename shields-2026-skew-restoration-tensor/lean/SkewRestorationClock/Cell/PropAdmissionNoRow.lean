/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/PropAdmissionNoRow.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.PropAdmissionEither
import SkewRestorationClock.Windows.BordersWinCellSchur
import SkewRestorationClock.Probes.SingleRow

/-!
# `PropAdmission` from the final statement: a single-row cell needs no separate input

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

`admits_row_cell`: if a cell of the mate, the profile of a component of a `Setting` of span `p + w`,
has one row, it is a translate of the inner `E` of the chart: its skew Schur function is that of `E`
(`cellSchur_mate_comp_eq_E`), `E` is connected, and a connected skew diagram with the Schur function of
a row is a translate of it (`eq_translate_of_cellSchur_eq_of_isLine`).  The chart's own mark
`χ.ω` is then a legal mark with the inner a translate of the cell.  So the hypothesis `1 ≤ kK` of
`prop_admission_cell_either_final'` is only needed when the cell has at least two rows.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

theorem admits_row_cell {m p w : ℕ} {f : Lambda} {P₁ P₂ : Profile (m + 1)} {χ : Chart}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hch : χ.IsChartOf P₁.cells) (S : Setting p w (p + w) f P₁ P₂) {i : ℕ} (hi : i < S.O₂.r)
    (hrow : (compSet (profCols P₂) (S.O₂.a (i + 1)) (S.O₂.e i)).card - 1 = 0) :
    AdmitsLegalMark p w (compProfile (S.O₂.flags.comp i hi)).cells := by
  subst hwid
  obtain ⟨u, hu⟩ := hch
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ ⟨u, hu⟩
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  have hLH := chart_largeHeights (χ := χ) ⟨hχ, hper⟩ hu
  have hES := cellSchur_mate_comp_eq_E S hω hωp rfl hp2 hχ.1 rfl hu hLH hi
  have hKc := isConnectedSkew_compProfile (S.O₂.flags.comp i hi)
  have h1 : numRows (compProfile (S.O₂.flags.comp i hi)).cells = 1 := by
    have := numRows_translate_cells (compProfile (S.O₂.flags.comp i hi)) 0
    rw [SkewGluing.translate_zero] at this
    rw [this]; omega
  obtain ⟨t, ht⟩ := eq_translate_of_cellSchur_eq_of_isLine hKc
    (Or.inl (isRowDiagram_of_numRows_eq_one h1)) hω.1.1.1 hES.symm
  exact ⟨χ.ω, hω, hωp, rfl, t, ht⟩

/-- **`PropAdmission` from `prop_admission_cell_either_final'`**, given that the mate begins and ends
as the source or as its half-turn (`WordsEither`).  A single-row cell is handled by `admits_row_cell`. -/
theorem propAdmission_of_final_rows (hwords : WordsEither) :
    Grid.PropAdmission := by
  intro F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl S k hk1 hk2
  classical
  have hwd := hwords F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge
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
  rcases hwd with hw | hw
  · exact admits_comp_of_chart hχ hper rfl rfl hch hS' hpos hcells hw hKc hKl hKk
  · -- the half-turned source
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    have hchR : χ.rotate.IsChartOf P₁.rotate.cells :=
      ⟨(((m + 1 : ℕ) : ℤ), P₁.xi 0 + ((m + 1 : ℕ) : ℤ) - 1) + t, by
        rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
    have hSR : P₁.rotate.schur = P₂.schur := by rw [Profile.schur_rotate]; exact hS'
    have hMR : span χ.rotate.D = span χ.D := by
      show span (SkewGluing.rotate χ.D) = span χ.D
      rw [span_rotate]
    exact admits_comp_of_chart (P₁ := P₁.rotate) (χ := χ.rotate) hχ.rotate hper
      (MarkedInner.width_rotate χ.ω) hMR hchR hSR hpos hcells hw hKc hKl hKk

end SkewRestorationClock.Cell
