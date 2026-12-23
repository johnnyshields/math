/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionA1Layout.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionChartAssembly
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Grid.EndCutsLt
import SkewRestorationClock.Grid.NormalProfiles

/-!
# The layout hypotheses of `lem:free-action` at the head `a = 1` from the chart and the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, first paragraph of the proof: "For `a = 1` freeness gives `b ≥ 2p`.  In either
case `a p + w ≤ S` and `a p + w < b`").

`a1_layout`: for a proper legal chart `χ` of pitch `p`, width `w` and outer of span `M`, any Schur
mate `P₂`, a positive component `[A, B]` of the mate of span `B - A ≥ 2 p + w` (that is, `t ≥ 2`
for `B - A = t p + w`) and the head `1` not covered by a large component, the following hold:
`span P₂ = M p + w`, `2 ≤ M`, the cuts of the proper board of `P₂` at `w + 1`, `M p`, `p`
(the end cuts, `chart_source_end_cuts_of_lt`) and at `p + (w + 1)` (the free head, 
`freeHeadCuts_chart_source`); a `Setting` of the prime `f` of the component with
`f = c X_S + r` (`S = (B - A).toPNat'`, `c ≠ 0`, `c`, `r` free of `h_S`:
`prime_form_of_profileOcc`), and `p ≤ B - A`, `p + w < B - A`.  These are the hypotheses `hspanP`,
`hpos`, `hw`, `haM`, `hcut1`, `hcut2`, `c1`, `cH`, `hfe`, `hc`, `hcS`, `hr`, `haS`, `hlt`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Compensation SkewRestorationClock.Domino PowerSeries MvPolynomial

theorem a1_layout {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (ht2 : 2 * p + w ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l)) :
    Prof.span P₂ = M * p + w ∧ 2 ≤ M ∧
      IsCut (Prof.properPaddedInverse P₂) (w + 1) ∧ IsCut (Prof.properPaddedInverse P₂) (M * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (1 * p) ∧
      IsCut (Prof.properPaddedInverse P₂) (1 * p + (w + 1)) ∧
      ∃ S : Setting p w (B - A) (compProfile h0).schur P₁ P₂, ∃ c r' : Lambda,
        (compProfile h0).schur = c * X (B - A).toPNat' + r' ∧ c ≠ 0 ∧
          (B - A).toPNat' ∉ c.vars ∧ (B - A).toPNat' ∉ r'.vars ∧ p ≤ B - A ∧ p + w < B - A := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hspP₁ : Prof.span P₁ = M * p + w := (Prof.span_cells (P := P₁)).symm.trans hspF
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans hspP₁
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨e1, -⟩, ⟨e2, -⟩, -, ⟨e4, -⟩⟩ := chart_source_end_cuts_of_lt (M' := M') hS hχ hch hper
    hwid hp2 (by omega) hwp hspF
  have hfc := freeHeadCuts_chart_source hS hχ hch hper hwid hspD ⟨A, B, h0, hl⟩ hIH hωK hperK
    hKspan hKwin
  have hnc : ¬ (∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l) := by
    rintro ⟨a₀, l, h1, h2, h3⟩
    exact hfree a₀ l h1 ⟨h2, h3⟩
  obtain ⟨-, cH⟩ := hfc 1 (by omega) hnc
  have hp0 : 0 < p := by omega
  refine ⟨hspP₂, hM2, e1, e4, by simpa using e2, cH, ?_⟩
  have hP := Cell.properDet_eq_of_schur_eq hS (by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    have a1 := P₁.xi_pos 0
    have a2 := P₂.xi_pos 0
    have : (P₁.xi 0).toNat = (P₂.xi 0).toNat := h1
    omega)
  obtain ⟨u, hu⟩ := hch
  obtain ⟨S, -, -⟩ := setting_of_component_of_chart ⟨hχ, hper⟩ hu hwid hS hP h0 hl
  obtain ⟨c, r', hfe, hc, hcS, hr⟩ := prime_form_of_profileOcc S.O₂ S.hs S.hd
  exact ⟨S, c, r', hfe, hc, hcS, hr, hl, by omega⟩

end SkewRestorationClock.Grid
