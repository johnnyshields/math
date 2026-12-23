/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PropAdmissionClass
import SkewRestorationClock.Windows.BordersWinCellSchur

/-!
# `s_K = s_E` for the large components of the mate of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`: "The diagram \(K\) of `lem:windows` has span \(S=p+w\) and \(s_K=s_E\)") and «Whole
components and the two end windows» (`lem:windows`: "At \(l=1\) ... the component is a realization
of \(s_E\)").

`cellSchur_comp_eq_E_of_chart`: a positive component of span \(p+w\) of a Schur mate of a chart
source has the skew Schur function of the inner of the chart (`cellSchur_mate_comp_eq_E` at the
`Setting` of the component, the composite source having `LargeHeights`).  `cellSchurE_of_chart` is
`CellSchurE`.  `propAdmission_of_classAt` is `propAdmission_of_class` with this input discharged:
`PropAdmission` follows from the classification of the Schur mates of the inner alone.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

private theorem xi_zero_eq_schur_cs {r : ℕ} {Q R : Profile (r + 1)} (h : Q.schur = R.schur) :
    Q.xi 0 = R.xi 0 := by
  have h1 := span_eq_of_cellSchur_eq Q.isConnectedSkew_cells R.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact h)
  rw [Prof.span_cells (P := Q), Prof.span_cells (P := R)] at h1
  have a1 := Q.xi_pos 0
  have a2 := R.xi_pos 0
  have : (Q.xi 0).toNat = (R.xi 0).toNat := h1
  omega

/-- **A large component of a Schur mate of a chart source has the Schur function of the inner.** -/
theorem cellSchur_comp_eq_E_of_chart {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hp : 2 ≤ p) (hspD : span χ.D = M)
    (hN : SkewGluing.span P₁.cells = M * p + w) {A B : ℕ}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A) (hsp : B - A = p + w) :
    cellSchur (compProfile h0).cells = cellSchur χ.ω.E := by
  have hP := Cell.properDet_eq_of_schur_eq hS (xi_zero_eq_schur_cs hS)
  obtain ⟨u, hu⟩ := hch
  obtain ⟨S, ⟨i, hi, hai⟩, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0 hl
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hχ.2.2.2
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hχ.2.2.2 hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hLH := largeHeights_compose hχ.2.2.2 hωp hp hph hχ.1
  have hsp' := span_compose_nat hχ.2.2.2 hωp hχ.1
  have hspan : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  have hDM : span (χ.ω.compose χ.D) = M * p + χ.ω.width := by
    rw [hsp', hspD, hwid]
  rw [hDM] at hLH
  have key : ∀ s, s = p + w → ∀ (S' : Windows.Setting p w s (compProfile h0).schur P₁ P₂)
      (i : ℕ) (hi : i < S'.O₂.r),
      cellSchur (compProfile (S'.O₂.flags.comp i hi)).cells = cellSchur χ.ω.E := by
    intro s hs S' i hi
    subst hs
    exact cellSchur_mate_comp_eq_E S' hχ.2.2.2 hωp hwid hp hχ.1 hspD hu
      (by rw [hspan, ← hwid]; exact hLH) hi
  have h1 := key (B - A) hsp S i hi
  have hb : S.O₂.e i = A + (B - A) := by rw [S.O₂.e_eq i hi, hai]
  rw [compProfile_cells_congr P₂ (S.O₂.flags.comp i hi) h0 hai (by omega)] at h1
  exact h1

/-- **`CellSchurE`**: `s_K = s_E` for the large components of a mate with only cell components. -/
theorem cellSchurE_of_chart : CellSchurE := by
  intro F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl
  obtain ⟨hχ, hper⟩ := hχp
  have hch : χ.IsChartOf P₁.cells := isChartOf_cells hF P₁ u hFu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  exact cellSchur_comp_eq_E_of_chart hS.symm hχ hch hper rfl hp2 rfl hspF h0 hl
    (hlarge A B h0 hl)

/-- **`PropAdmission` at one chart from the classification at span `p + w` alone.** -/
theorem propAdmission_at_classAt {F : Diagram} {χ : Chart} {p : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : ¬ IsRibbon χ.D)
    (hpos : 0 < χ.ω.width) {m : ℕ}
    {P₁ P₂ : Profile (m + 1)} {u : ℤ × ℤ} (hFu : F = translate u P₁.cells)
    (hS : P₂.schur = P₁.schur)
    (hlarge : ∀ (A B : ℕ) (_ : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      B - A = p + χ.ω.width)
    (hC : ClassifyAtSpan (p + χ.ω.width)) {A B : ℕ}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (S : Windows.Setting p χ.ω.width (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ) (hk1 : 1 ≤ k)
    (hk2 : k ≤ S.O₂.r) : AdmitsLegalMark p χ.ω.width (S.cellOf k) :=
  propAdmission_at_span hχp hF hpos hFu hS hlarge hC
    (fun A B h0 hl => cellSchurE_of_chart F χ p hχp hF hD hpos m P₁ P₂ u hFu hS hlarge A B h0 hl)
    h0 hl S k hk1 hk2

/-- **`PropAdmission` from the classification of the Schur mates of the inner at every
span.** -/
theorem propAdmission_of_classAt (hC : ∀ N, ClassifyAtSpan N) : Grid.PropAdmission :=
  propAdmission_of_class hC cellSchurE_of_chart

/-- **`NonribbonPrivate` from the classification of the Schur mates of the inner at every
span.** -/
theorem nonribbonPrivate_of_classAt (hC : ∀ N, ClassifyAtSpan N) : Ribbon.NonribbonPrivate :=
  nonribbonPrivate_of_class hC cellSchurE_of_chart

end SkewRestorationClock.Cell
