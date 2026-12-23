/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.NonribbonPrivateInduction
import SkewRestorationClock.Grid.PrivateReturnChartSource

/-!
# `lem:private-return` when every large component of the mate is a cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`) in the setting of `sec:cell`: every large component of the Schur mate is a cell
component (`hcells`).

* `hIH_of_cells`: the induction hypothesis of the lemma is vacuous, since no occurrence has a cell longer
  than `p + w`;
* `privateCalibrationInputs_of_cells`: `PrivateCalibrationInputs` from `hcells` and the legal mark of
  `prop:admission` on the occurrence cells (`AdmitsLegalMark`), with no induction on `thm:pitch`;
* `privateReturnFinal_of_cells`: every conclusion of `lem:private-return` (`PrivateReturnFinal`) at a chart
  source with a nonribbon outer and `w + 2 ≤ p`, from `hcells` and `AdmitsLegalMark` on the occurrence
  cells.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Cell PowerSeries

/-- **The induction hypothesis is vacuous when every large component is a cell.** -/
theorem hIH_of_cells {r p w : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w)) :
    ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k) := by
  intro A B h0 hl S k hk1 hk hbig
  exfalso
  rw [S.span_cellOf k hk, if_neg (by omega)] at hbig
  have := hcells A B h0 hl
  omega

/-- **`PrivateCalibrationInputs` from the cell setting and the marks of `prop:admission`.** -/
theorem privateCalibrationInputs_of_cells {r p w : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hD : ¬ IsRibbon χ.D)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hadm : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k → k ≤ S.O₂.r →
        AdmitsLegalMark p w (S.cellOf k)) :
    PrivateCalibrationInputs P₁ P₂ p w := by
  have hIH := hIH_of_cells (P₁ := P₁) hcells
  refine ⟨hIH, ?_⟩
  obtain ⟨⟨A, B, h0, hl⟩, K, -, -, hall⟩ :=
    lem_windows_of_nonribbon_chart hS hχ hch hper hwid hD hIH
  obtain ⟨S, -, hWA, -⟩ := hall A B h0 hl
  have hr0 : 0 < S.O₂.r := S.O₂.r_pos
  have hr : 1 ≤ S.O₂.r := hr0
  have hcell : S.cellOf 1 = (compProfile (S.O₂.flags.comp 0 hr0)).cells := by
    show S.cellOf (0 + 1) = _
    simp only [Setting.cellOf, hr0, dite_true]
  have hne : (S.cellOf 1).Nonempty := by
    rw [hcell]; exact (compProfile (S.O₂.flags.comp 0 hr0)).isConnectedSkew_cells.2.1
  obtain ⟨ω, hω, hωp, hωw, u, hu⟩ := hadm A B h0 hl S 1 le_rfl hr
  have hspE : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
  rw [hωp, hωw] at hspE
  refine ⟨ω, hω, hωp, by exact_mod_cast hspE, ?_⟩
  rw [hu]
  exact (windowsAgree_translate_self hne u p).trans (hWA 1 hr)

/-- **Every conclusion of `lem:private-return` in the cell setting.**  Inputs: the cell setting of the
mate (`hcells`) and the legal marks of `prop:admission` on its occurrence cells. -/
theorem privateReturnFinal_of_cells {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hw2 : w + 2 ≤ p)
    (hD : ¬ IsRibbon χ.D)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hadm : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k → k ≤ S.O₂.r →
        AdmitsLegalMark p w (S.cellOf k)) :
    ∃ (ωK : MarkedInner) (t : ℕ)
      (LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField)
      (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      GriddedBelow p (t * p + 1) R ∧ GriddedBelow p (t * p + 1) R' ∧
      PrivateReturnFinal P₂ ωK.E LT R R' p w M (LargeComp P₂ p w) := by
  have hin := privateCalibrationInputs_of_cells hS hχ hch hper hwid hD hcells hadm
  obtain ⟨hIH, ωK, hωK, hperK, hKspan, hKwin⟩ := hin
  obtain ⟨hlarge, -⟩ := lem_windows_of_nonribbon_chart hS hχ hch hper hwid hD hIH
  obtain ⟨t, LT, R, R', h1, h2, h3, h4, hfin⟩ :=
    privateReturnFinal_chart_source hS hχ hch hper hwid hspD
      (let ⟨A, B, h, hl⟩ := hlarge; ⟨A, B, h, hl⟩) hIH hωK hperK hKspan hKwin hw2 hD
  exact ⟨ωK, t, LT, R, R', h1, h2, h3, h4, hfin⟩

/-- **The conclusions of `lem:private-return` at `w + 1 = p` in the cell setting** (the private interval
is empty; `PrivateReturnFinalW`). -/
theorem privateReturnFinalW_of_cells {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hw1 : w + 1 = p)
    (hD : ¬ IsRibbon χ.D)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hadm : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k → k ≤ S.O₂.r →
        AdmitsLegalMark p w (S.cellOf k)) :
    ∃ (ωK : MarkedInner) (t : ℕ)
      (LT : Matrix (Fin (Prof.span P₂ + 1)) (Fin (Prof.span P₂ + 1)) LambdaField)
      (R R' : LambdaField⟦X⟧), 1 ≤ t ∧ (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      GriddedBelow p (t * p + 1) R ∧ GriddedBelow p (t * p + 1) R' ∧
      PrivateReturnFinalW P₂ ωK.E LT R R' p w M (LargeComp P₂ p w) := by
  have hin := privateCalibrationInputs_of_cells hS hχ hch hper hwid hD hcells hadm
  obtain ⟨hIH, ωK, hωK, hperK, hKspan, hKwin⟩ := hin
  obtain ⟨hlarge, -⟩ := lem_windows_of_nonribbon_chart hS hχ hch hper hwid hD hIH
  obtain ⟨t, LT, R, R', h1, h2, h3, h4, hfin⟩ :=
    privateReturnFinalW_chart_source_wp1 hS hχ hch hper hwid hspD
      (let ⟨A, B, h, hl⟩ := hlarge; ⟨A, B, h, hl⟩) hIH hωK hperK hKspan hKwin hw1
  exact ⟨ωK, t, LT, R, R', h1, h2, h3, h4, hfin⟩

end SkewRestorationClock.Grid
