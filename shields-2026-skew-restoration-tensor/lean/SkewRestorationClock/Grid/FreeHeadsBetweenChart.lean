/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeHeadsBetweenChart.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CellSandwichChart
import SkewRestorationClock.Grid.FreeCutsCalibrated
import SkewRestorationClock.Cell.AdmissionCases

/-!
# `FirstHeadBetween` at a free head of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `thm:pitch` ("On a free head the preceding
argument gives one of the two neutral choices.  Thus every full head support contains the terminal support of
`K` and is contained in its initial support"), after `lem:free-action`, `lem:native-pair` and `eq:free-first`.

`firstHeadBetween_free_chart_source`: for a chart source with a mark and a head `j` of the mate outside every
large interval, `Cell.FirstHeadBetween` of the proper selections at `(j p, M p)` follows from
`Cell.firstHeadBetween_of_incl` with the three cuts supplied by the calibration (`freeHeadCuts_chart_source`: the
two cuts of the free head, and the cut at `M p`, the last head being free).  The inputs left are the two of
that theorem: the initial inclusion `Incl w (j p)` of `lem:include` and the equality `eq:free-first` of the
head block at `j p` with the terminal head block on `R_0`.

`FreeHeadNative` collects those two inputs over all charts and free heads;
`freeHeadsBetweenInputInd_of_native`: `FreeHeadsBetweenInput` (with the induction hypothesis) from
`PropAdmission` and `FreeHeadNative`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Cell PowerSeries Matrix

/-- **`FirstHeadBetween` at a free head of a chart source, from the calibration and the two inputs of
`Cell.firstHeadBetween_of_incl`.** -/
theorem firstHeadBetween_free_chart_source {r p w M j : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (hlarge : ∃ A B, IsPosComp (profRows P₂, profCols P₂) A B ∧ p ≤ B - A)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    {ωK : MarkedInner} (hωK : ωK.IsLegal) (hperK : ωK.period = p) (hKspan : span ωK.E = p + w)
    (hKwin : WindowsAgree p ωK.E P₂.cells) (hjM : j ≤ M)
    (hj : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ j ∧ j ≤ a + l)
    (hbm : M * p + w = Prof.span P₂) (hw0 : 0 + (w + 1) ≤ Prof.span P₂ + 1)
    (hws : j * p + (w + 1) ≤ Prof.span P₂ + 1)
    (hinc : Incl w (j * p) hw0 hws (Finset.univ.image (Prof.properCol P₂))
      (Finset.univ.image (Prof.properRow P₂)))
    (hfree : ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) (j * p) (j * p)
          (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) (M * p) (M * p)
          (w + 1) *ᵥ x) :
    FirstHeadBetween (Finset.univ.image (Prof.properCol P₂)) (Finset.univ.image (Prof.properRow P₂))
      (j * p) (M * p) w hbm hw0 hws := by
  have hFC := freeHeadCuts_chart_source hS hχ hch hper hwid hspD hlarge hIH hωK hperK hKspan hKwin
  obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hp0 : 0 < p := by omega
  have hnM : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ M ∧ M ≤ a + l := by
    rintro ⟨a, l, hl, -, hM⟩
    have := hl.lt_M hp0 hbm.symm
    omega
  exact firstHeadBetween_of_incl hbm (Prof.isPaddedInverse_properPaddedInverse (P := P₂))
    (Prof.properPadded_zero_notMem P₂) (Prof.properPadded_last_notMem P₂) hw0 hws
    (hFC j hjM hj).1 (hFC j hjM hj).2 (hFC M le_rfl hnM).1 hinc hfree

/-- **The two inputs of `firstHeadBetween_of_incl` at every free head**: the initial inclusion of
`lem:include` and `eq:free-first` for the head against the terminal head. -/
def FreeHeadNative : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ j, 1 ≤ j → j < span χ.D →
        (∀ a l, LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          ∀ (hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1)
            (hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1),
            Incl χ.ω.width (j * p) hw0 hws (Finset.univ.image (Prof.properCol PH))
              (Finset.univ.image (Prof.properRow PH)) ∧
            ∀ x, rhoRow χ.ω.width (boardW (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) ⬝ᵥ x = 0 →
              Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (j * p)
                  (j * p) (χ.ω.width + 1) *ᵥ x =
                Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
                  (span χ.D * p) (span χ.D * p) (χ.ω.width + 1) *ᵥ x

/-- **`FreeHeadsBetweenInput` from `prop:admission` and the native inputs at the free heads.** -/
theorem freeHeadsBetweenInputInd_of_native (hadm : PropAdmission) (hN : FreeHeadNative) :
    FreeHeadsBetweenInputInd := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree r PH v hHv hw0 hws hbm
  obtain ⟨m, P₁, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : P₁.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = P₁.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq P₁ PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf P₁.cells := by
    obtain ⟨t, ht⟩ := hF
    refine ⟨-u + t, ?_⟩
    rw [eq_translate_symm hu, ht, SkewGluing.translate_translate]
  have hcard : P₁.cells.card = n := by rw [← hn, hu, card_translate]
  obtain ⟨hIH, ωK, hωK, hperK, hKspan, hKwin⟩ :=
    privateCalibrationInputs_of_induction hS' hχ.1 hch hχ.2 rfl hD (hcard ▸ ih)
      (fun hcells A B h0 hl S k hk1 hk2 => by
        rcases Nat.eq_zero_or_pos χ.ω.width with h0w | hpos
        · refine admitsLegalMark_of_width_zero h0w (connected_cellOf S hk1 hk2) ?_
          have e : span (S.cellOf k) = B - A := by
            obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
            rw [S.span_cellOf (i + 1) hk2, if_neg (by omega)]
          rw [e]; exact hcells A B h0 hl
        · exact hadm F χ p hχ hF hD hpos m P₁ PH u hu hS'.symm hcells A B h0 hl S k hk1 hk2)
  obtain ⟨⟨A, B, h0, hl⟩, -⟩ := lem_windows_of_nonribbon_chart hS' hχ.1 hch hχ.2 rfl hD hIH
  have hj' : ¬ ∃ a l, LargeComp PH p χ.ω.width a l ∧ a ≤ j ∧ j ≤ a + l := by
    rintro ⟨a, l, ⟨A', B', h0', hl', hA', hB'⟩, h1, h2⟩
    exact hfree a l ⟨_, PH, v, hHv, A', B', h0', hl', hA', hB'⟩ ⟨h1, h2⟩
  obtain ⟨hinc, hfr⟩ := hN n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hfree PH v hHv hw0 hws
  exact firstHeadBetween_free_chart_source hS' hχ.1 hch hχ.2 rfl rfl ⟨A, B, h0, hl⟩ hIH hωK hperK
    hKspan hKwin hjM.le hj' hbm hw0 hws hinc hfr

/-- **`NonribbonHeadLayoutP` from `prop:admission` and the native inputs at the free heads.** -/
theorem nonribbon_headLayoutP_of_native (hadm : PropAdmission) (hN : FreeHeadNative) :
    NonribbonHeadLayoutP :=
  nonribbon_headLayoutP_of_propAdmission hadm (freeHeadsBetweenInputInd_of_native hadm hN)

end SkewRestorationClock.Grid
