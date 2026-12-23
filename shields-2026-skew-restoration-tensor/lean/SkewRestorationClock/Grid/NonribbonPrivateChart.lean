/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/NonribbonPrivateChart.lean (private-word comparison from calibration inputs)
import SkewRestorationClock.Grid.PrivateReturnChartSource
import SkewRestorationClock.Probes.Nonribbon
import SkewRestorationClock.Grid.ProfilePresentation

/-!
# `NonribbonPrivate` from the calibration inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`) as the statement `NonribbonPrivate` consumes.

`PrivateCalibrationInputs P₁ P₂ p w` collects what `lem:private-return` reads of the pair beyond the chart:
the induction hypothesis on the occurrences of the mate (`hIH`) and a legal mark `ωK` of pitch `p` with inner
of span `p + w` whose first and last windows agree with those of the mate (the mark that `prop:admission`
supplies when every occurrence is a cell).  A large component of the mate is not an input
(`Domino.lem_windows_of_nonribbon_chart`).

`nonribbonPrivateAt_of_inputs`: for a chart source with a nonribbon outer, `∃ K, PrivateBitsFromK` for the mate,
under `PrivateCalibrationInputs` when `w + 2 ≤ p`, and with no input at `w + 1 = p` (the private window is
empty).

`nonribbonPrivate_of_calibration_inputs`: `NonribbonPrivate`, from the inputs at every chart with
`w + 2 ≤ p`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino PowerSeries

/-- **What `lem:private-return` reads of a pair beyond the chart.** -/
def PrivateCalibrationInputs {n₁ n₂ : ℕ} (P₁ : Profile n₁) (P₂ : Profile n₂) (p w : ℕ) : Prop :=
  (∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
    ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
    k ≤ S.O₂.r → p + w < span (S.cellOf k) →
    ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
      χ'.IsChartOf (S.cellOf k)) ∧
  ∃ ωK : MarkedInner, ωK.IsLegal ∧ ωK.period = p ∧ span ωK.E = p + w ∧
    WindowsAgree p ωK.E P₂.cells

/-- **The private words of the mate of a chart source with a nonribbon outer.** -/
theorem nonribbonPrivateAt_of_inputs {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M) (hD : ¬ IsRibbon χ.D)
    (hin : w + 2 ≤ p → PrivateCalibrationInputs P₁ P₂ p w) :
    ∃ K : Diagram, PrivateBitsFromK p w M P₂.cells K := by
  obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hwp
  by_cases hw2 : w + 2 ≤ p
  · obtain ⟨hIH, ωK, hωK, hperK, hKspan, hKwin⟩ := hin hw2
    obtain ⟨hlarge, -⟩ := lem_windows_of_nonribbon_chart hS hχ hch hper hwid hD hIH
    obtain ⟨t, LT, R, R', -, -, -, -, hfin⟩ :=
      privateReturnFinal_chart_source hS hχ hch hper hwid hspD
        (let ⟨A, B, h, hl⟩ := hlarge; ⟨A, B, h, hl⟩) hIH hωK hperK hKspan hKwin hw2 hD
    exact ⟨ωK.E, hfin.bits⟩
  · exact ⟨P₂.cells, fun i _ r hr1 hr2 => by omega⟩

/-- **`NonribbonPrivate` from the calibration inputs.**  `hin`: at every chart of the nonribbon case with
`w + 2 ≤ p`, the induction hypothesis on the occurrences of the mate and a legal mark.  The diagrams `F` and `H`
are translates of the cells of profiles with more than one row (`exists_profile_succ_of_chart`). -/
theorem nonribbonPrivate_of_calibration_inputs
    (hin : ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
      ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
        F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
          cellSchur H = cellSchur F → ∀ (m : ℕ) (P₁ P₂ : Profile (m + 1)) (u v : ℤ × ℤ),
            F = translate u P₁.cells → H = translate v P₂.cells → χ.ω.width + 2 ≤ p →
            PrivateCalibrationInputs P₁ P₂ p χ.ω.width) :
    Ribbon.NonribbonPrivate := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨m₁, P₁, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  obtain ⟨v, hv⟩ := hH.exists_translate_cells
  generalize cellProfile H = c at hv
  obtain ⟨n₂, P₂⟩ := c
  have hS' : P₁.schur = P₂.schur := by
    have h1 : cellSchur H = P₂.schur := by rw [hv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m₁ + 1 = n₂ := profile_index_eq P₁ P₂ hS'
  subst hm
  have hch : χ.IsChartOf P₁.cells := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨-u + t, ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  obtain ⟨hspanF, -, -, -, -⟩ := hχ.span_data hF
  obtain ⟨K, hK⟩ := nonribbonPrivateAt_of_inputs hS' hχ.1 hch hχ.2 rfl rfl hD
    (fun hw2 => hin n ih F χ p hχ hF hn hD H hH hS _ P₁ P₂ u v hu hv hw2)
  refine ⟨K, fun i hi r hr1 hr2 => ?_⟩
  have hspH : span P₂.cells = span χ.D * p + χ.ω.width := by
    have e1 : span P₂.cells = span P₁.cells := by
      rw [Prof.span_cells, Prof.span_cells]; exact span_eq_of_schur_eq' P₂ P₁ hS'.symm
    have e2 : span P₁.cells = span F := by rw [hu, SkewGluing.span_translate]
    rw [e1, e2, hspanF]
  have hC := P₂.isConnectedSkew_cells
  have hle : i * p + r ≤ span P₂.cells := by
    have : (i + 1) * p ≤ span χ.D * p := Nat.mul_le_mul_right p hi
    have e : (i + 1) * p = i * p + p := by ring
    omega
  have := hK i hi r hr1 hr2
  rw [hv, wordX_translate hC v hle, wordY_translate hC v hle]
  exact this

end SkewRestorationClock.Grid
