/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PrivateReturnInd
import SkewRestorationClock.Cell.CrossFree
import SkewRestorationClock.Grid.ExtensionFull
import SkewRestorationClock.Grid.CalibrationFull
import SkewRestorationClock.Grid.FreeCutsSmall

/-!
# `lem:extension` and `lem:calibration` in the cell setting from `PropAdmissionInd`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`, `lem:calibration`) when every large component of the mate is a cell component.

Both lemmas read the same four inputs as `lem:private-return`: the induction hypothesis `hIH`, a legal mark
`ωK` of pitch `p` on `K`, its span `p + w` and its windows (`WindowsAgree p ωK.E P₂.cells`).  In the cell
setting they are `privateCalibrationInputs_of_cells`, with the marks of `prop:admission` from
`PropAdmissionInd` (`adm_of_propAdmissionInd`).

* `lem_extension_of_cells_ind`: `ExtendsThrough` of both ratios over every large component.
* `lem_calibration_of_cells_ind`: both ratios of the trial gridded through `t p`; `NoSmallCrossing` is
  `noSmallCrossing_of_freeHeadCuts` of the free-head cuts of the cell setting (`freeHeadCuts_of_cells`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Cell PowerSeries

/-- **`lem:extension` in the cell setting from `PropAdmissionInd`.** -/
theorem lem_extension_of_cells_ind (hAI : PropAdmissionInd) {r p w M n : ℕ}
    {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hD : ¬ IsRibbon χ.D) (ih : ∀ m < n, Ribbon.ThmPitchAt m) (hn : P₁.cells.card = n)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w)) :
    ∃ (ωK : MarkedInner) (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' M a Dk ∧
      ExtendsThrough p w (LargeComp P₂ p w) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
      ExtendsThrough p w (LargeComp P₂.rotate p w)
        (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
  obtain ⟨hIH, ωK, hωK, hperK, hKspan, hKwin⟩ := privateCalibrationInputs_of_cells hS hχ hch hper
    hwid hD hcells (adm_of_propAdmissionInd hAI hS hχ hch hper hwid hD ih hn hcells)
  obtain ⟨r', a, Dk, hlay, h1, h2⟩ :=
    lem_extension_chart_source hS hχ hch hper hwid hspD hIH hωK hperK hKspan hKwin
  exact ⟨ωK, r', a, Dk, hlay, h1, h2⟩

/-- **`lem:calibration` in the cell setting from `PropAdmissionInd`.**  `K`, `hini`, `hterm`, `hKwinM` are
the setting of `sec:cell`; they give the cuts of the free heads and hence `NoSmallCrossing`. -/
theorem lem_calibration_of_cells_ind (hAI : PropAdmissionInd) {r p w M n kk : ℕ}
    {P₁ P₂ : Profile (r + 1)} (K : Profile kk)
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hD : ¬ IsRibbon χ.D) (ih : ∀ m < n, Ribbon.ThmPitchAt m) (hn : P₁.cells.card = n)
    (hsK : Prof.span K = p + w)
    (hini : ∀ j, j < p → wordX P₂.cells j = wordX K.cells j ∧ wordY P₂.cells j = wordY K.cells j)
    (hterm : ∀ c, c < p → wordX P₂.cells (Prof.span P₂ - c) = wordX K.cells (p + w - c) ∧
      wordY P₂.cells (Prof.span P₂ - c) = wordY K.cells (p + w - c))
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w))
    (hKwinM : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    ∃ (ωK : MarkedInner) (t : ℕ), 1 ≤ t ∧ (∃ a, LargeComp P₂ p w a t) ∧
      (∀ a l, LargeComp P₂ p w a l → l ≤ t) ∧
      ∃ (r' : ℕ) (a : ℕ → ℕ) (Dk : ℕ → Diagram), TrialLayout r' M a Dk ∧
        GriddedBelow p (t * p + 1) (ratioP P₂ (ωK.compose (trialOuter r' M a Dk))) ∧
        GriddedBelow p (t * p + 1) (ratioM P₂ (ωK.compose (trialOuter r' M a Dk))) := by
  obtain ⟨hIH, ωK, hωK, hperK, hKspan, hKwin⟩ := privateCalibrationInputs_of_cells hS hχ hch hper
    hwid hD hcells (adm_of_propAdmissionInd hAI hS hχ hch hper hwid hD ih hn hcells)
  obtain ⟨hlarge, -⟩ := lem_windows_of_nonribbon_chart hS hχ hch hper hwid hD hIH
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  have hspP₂ : Prof.span P₂ = M * p + w :=
    (span_eq_of_schur_eq' P₂ P₁ hS.symm).trans ((Prof.span_cells (P := P₁)).symm.trans hspF)
  have hSmall : NoSmallCrossing P₂ p w :=
    noSmallCrossing_of_freeHeadCuts hwp hspP₂
      (freeHeadCuts_of_cells K hS hχ hch hper hwid hspD hsK hini hterm hcells hKwinM)
  obtain ⟨t, ht1, hmaxA, hmaxl, rest⟩ :=
    lem_calibration_chart_source hS hχ hch hper hwid hspD
      (let ⟨A, B, h, hl⟩ := hlarge; ⟨A, B, h, hl⟩) hIH hωK hperK hKspan hKwin hSmall
  exact ⟨ωK, t, ht1, hmaxA, hmaxl, rest⟩

end SkewRestorationClock.Grid
