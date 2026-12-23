-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RowAxis.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RowAxis.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RowAxis.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RowLayerColumn
import SkewRibbonPeriod.Reduction.FreshDescent.OneLine

/-!
# Terminal row-line actions

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:line-entry`): "at the terminal line alternative read both natives as
row-line actions. ... If the source outer is a row, row-count invariance makes the fine parent a
row, and the actual fine row action makes its outer a row.  If the source outer is a column of
length at least two, [...] so `Q ∣ P`".

`profile_rows_zero_iff_row`: a connected diagram has a single row exactly when it is a row diagram.
`terminal_row_outer_row`, `terminal_row_outer_column`: for charts of Schur-equal parents with row
natives, a row outer on one side gives a row outer on the other, and a column outer of at least two
cells gives `Q ∣ P`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem profile_rows_zero_iff_row {D : Diagram} (hD : IsConnectedSkew D) :
    (cellProfile D).1 = 0 ↔ IsRowDiagram D := by
  obtain ⟨n, P, v, hv⟩ := hD.exists_profile
  have hP : cellProfile D = ⟨n, P⟩ := cellProfile_of_eq_translate hv
  rw [hP]
  simp only
  constructor
  · rintro rfl
    refine ⟨v.1, fun x hx => ?_⟩
    rw [hv] at hx
    have := mem_translate.mp hx
    obtain ⟨a, b⟩ := x
    have hmem : (a - v.1, b - v.2) ∈ P.cells := this
    obtain ⟨i, hi, -⟩ := Profile.mem_cells.mp hmem
    have : (i : ℤ) = 0 := by have := i.2; omega
    simp only at hi ⊢
    omega
  · rintro ⟨r, hr⟩
    by_contra hn
    have hn1 : 1 ≤ n := by omega
    have row : ∀ i : Fin (n + 1), ∃ b : ℤ, ((i : ℕ) : ℤ) = ((i : ℕ) : ℤ) ∧
        ((i : ℤ), b) ∈ P.cells := by
      intro i
      have h1 := Profile.card_cells_row P i
      have h2 : 0 < (P.cells.filter fun x => x.1 = ((i : ℕ) : ℤ)).card := by
        rw [h1]; exact P.r_pos i
      obtain ⟨x, hx⟩ := Finset.card_pos.mp h2
      simp only [Finset.mem_filter] at hx
      exact ⟨x.2, rfl, by simpa [← hx.2] using hx.1⟩
    obtain ⟨b0, -, h0⟩ := row 0
    obtain ⟨b1, -, h1⟩ := row ⟨n, by omega⟩
    have a0 : ((0 : ℤ), b0) + v ∈ D := by
      rw [hv]; exact mem_translate.mpr (by simpa using h0)
    have a1 : (((⟨n, by omega⟩ : Fin (n + 1)) : ℤ), b1) + v ∈ D := by
      rw [hv]; exact mem_translate.mpr (by simpa using h1)
    have e0 := hr _ a0
    have e1 := hr _ a1
    simp only [Prod.fst_add] at e0 e1
    omega

theorem exists_rowMark_of_row {ω : MarkedInner} (hω : ω.IsLegal) (hE2 : 2 ≤ ω.E.card)
    (hrow : IsRowDiagram ω.E) : ∃ (s : RowShift) (u : ℤ × ℤ), ω.IsRowMark s u := by
  obtain ⟨u, hE⟩ := exists_translate_rowCells_of_isRow hω.1.1 hrow
  obtain ⟨s, hs⟩ := hω.exists_isRowMark hE hE2
  exact ⟨s, u, hs⟩

theorem chart_schur_of_isChartOf {χ : Chart} {F : Diagram} (h : χ.IsChartOf F) :
    cellSchur F = cellSchur (χ.ω.compose χ.D) := by
  obtain ⟨t, rfl⟩ := h
  exact cellSchur_translate _ _

/-- **A row outer on one side gives a row outer on the other** (terminal row-line actions). -/
theorem terminal_row_outer_row {ρ ρ' : Chart} {Ft Ht : Diagram} (hρ : ρ.IsProperLegal)
    (hρ' : ρ'.IsProperLegal) (hF : ρ.IsChartOf Ft) (hH : ρ'.IsChartOf Ht)
    (hs : cellSchur Ft = cellSchur Ht) (hr : IsRowDiagram ρ.ω.E) (hr' : IsRowDiagram ρ'.ω.E)
    (hD : IsRowDiagram ρ.D) : IsRowDiagram ρ'.D := by
  obtain ⟨s, u, h⟩ := exists_rowMark_of_row hρ.2.2.2 hρ.2.2.1 hr
  obtain ⟨s', u', h'⟩ := exists_rowMark_of_row hρ'.2.2.2 hρ'.2.2.1 hr'
  have hs' : cellSchur (ρ.ω.compose ρ.D) = cellSchur (ρ'.ω.compose ρ'.D) := by
    rw [← chart_schur_of_isChartOf hF, ← chart_schur_of_isChartOf hH]; exact hs
  obtain ⟨n, P, hP⟩ : ∃ (n : ℕ) (P : Profile n), cellProfile ρ.D = ⟨n, P⟩ :=
    ⟨_, (cellProfile ρ.D).2, rfl⟩
  obtain ⟨n', P', hP'⟩ : ∃ (n' : ℕ) (P' : Profile n'), cellProfile ρ'.D = ⟨n', P'⟩ :=
    ⟨_, (cellProfile ρ'.D).2, rfl⟩
  obtain ⟨hn, -, -⟩ := rowLayer_eq h h' hρ.1 hρ'.1 hs' hP hP'
  have h0 : (cellProfile ρ.D).1 = 0 := (profile_rows_zero_iff_row hρ.1).2 hD
  rw [hP] at h0
  simp only at h0
  subst hn
  have : (cellProfile ρ'.D).1 = 0 := by rw [hP']; exact h0
  exact (profile_rows_zero_iff_row hρ'.1).1 this

/-- **A column outer of at least two cells forces `Q ∣ P`** (terminal row-line actions). -/
theorem terminal_row_outer_column {ρ ρ' : Chart} {Ft Ht : Diagram} (hρ : ρ.IsProperLegal)
    (hρ' : ρ'.IsProperLegal) (hF : ρ.IsChartOf Ft) (hH : ρ'.IsChartOf Ht)
    (hs : cellSchur Ft = cellSchur Ht) (hr : IsRowDiagram ρ.ω.E) (hr' : IsRowDiagram ρ'.ω.E)
    (hcol : IsColumnDiagram ρ.D) : ρ'.period.toNat ∣ ρ.period.toNat := by
  obtain ⟨s, u, h⟩ := exists_rowMark_of_row hρ.2.2.2 hρ.2.2.1 hr
  obtain ⟨s', u', h'⟩ := exists_rowMark_of_row hρ'.2.2.2 hρ'.2.2.1 hr'
  have hs' : cellSchur (ρ.ω.compose ρ.D) = cellSchur (ρ'.ω.compose ρ'.D) := by
    rw [← chart_schur_of_isChartOf hF, ← chart_schur_of_isChartOf hH]; exact hs
  have := row_layer_column_dvd h h' hρ.1 hcol hρ.2.1 hρ'.1 hs'
  have e1 : ρ.period = (s.q : ℤ) := h.period
  have e2 : ρ'.period = (s'.q : ℤ) := h'.period
  rw [e1, e2]
  simpa using this

end SkewRibbonPeriod
