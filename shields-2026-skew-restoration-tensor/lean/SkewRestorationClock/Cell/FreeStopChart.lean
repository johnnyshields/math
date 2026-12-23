/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopTwelve
import SkewRestorationClock.Cell.FreeStopHeights
import SkewRestorationClock.Operators.ChartFamilies

/-!
# The board data of `lem:enter` at the first head of a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:enter`, `prop:admission`).

`enterBoardData_of_chart`: for a proper legal chart `χ` of pitch `p`, width `w` and outer `D` (no ribbon
hypothesis) with source `PF` and a Schur mate `PH`, if the heads `0`, `1`, `M - 1`, `M` of the mate are free
(`FreeHeadCuts`), the board data `EnterBoardData` at the window `p` exists, with `LF` the proper board of
the source and `LH` that of the mate: the twelve cuts are `twelve_cuts_of_free`, the terminal values agree
(`board_of_profile`), the four inclusions of the source are `chart_source_incl`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words PowerSeries Matrix

/-- **The board data at the first head of a chart source with free heads `0, 1, M - 1, M`.** -/
theorem enterBoardData_of_chart {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF) {cov : ℕ → Prop}
    (hfc : FreeHeadCuts (hm ▸ Prof.properPaddedInverse PH) p χ.ω.width (span χ.D) cov)
    (ht : 1 < span χ.D) (f0 : ¬ cov 0) (f1 : ¬ cov 1) (fr : ¬ cov (span χ.D - 1))
    (fM : ¬ cov (span χ.D)) :
    ∃ D : EnterBoardData (Prof.span PF) χ.ω.width p,
      D.LF = Prof.properPaddedInverse PF ∧ D.LH = hm ▸ Prof.properPaddedInverse PH := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hFb, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχb : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6⟩⟩ :=
    twelve_cuts_of_free hFb hH h0F h0H hlF hlH hχb hspanP hfc (j := 1) ht.le f0 f1 fr fM
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p (by omega)
  have hws : p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have hincl := chart_source_incl hχ hF' PF v hFeq CF IF hFb p ⟨1, le_rfl, ht, (one_mul p).symm⟩ hws
  obtain ⟨i1, i2, i3, i4⟩ := hincl
  exact ⟨⟨Prof.properPaddedInverse PF, hm ▸ Prof.properPaddedInverse PH, CF, IF, CH, IH, hFb, hH,
    h0F, h0H, hlF, hlH, hχb, hws, by simpa using a1, by simpa using a2, a3, by simpa using a4,
    by simpa using a5, a6, by simpa using b1, by simpa using b2, b3, by simpa using b4,
    by simpa using b5, b6, i1, i2, i3, i4, by omega⟩, rfl, rfl⟩


/-- **The board data at the head `j` of a chart source with free heads `0, j, M - j, M`.** -/
theorem enterBoardData_of_chart_at {F : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF' : χ.IsChartOf F) {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1)) (v : ℤ × ℤ)
    (hFeq : F = translate v PF.cells) (hS : PF.schur = PH.schur)
    (hm : Prof.span PH = Prof.span PF) {cov : ℕ → Prop}
    (hfc : FreeHeadCuts (castBoard PH hm) p χ.ω.width (span χ.D) cov)
    {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < span χ.D) (f0 : ¬ cov 0) (fj : ¬ cov j)
    (fr : ¬ cov (span χ.D - j)) (fM : ¬ cov (span χ.D)) :
    ∃ D : EnterBoardData (Prof.span PF) χ.ω.width (j * p),
      D.LF = Prof.properPaddedInverse PF ∧ D.LH = castBoard PH hm := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF'
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hFb, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PF) rfl
  obtain ⟨CH, IH, hH, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PF) hm
  have hχb : coeff (Prof.span PF) (valueV (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) =
      coeff (Prof.span PF) (valueV (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) := by
    rw [hχF, hχH, hS]
  obtain ⟨⟨a1, a2, a3, a4, a5, a6⟩, ⟨b1, b2, b3, b4, b5, b6⟩⟩ :=
    twelve_cuts_of_free hFb hH h0F h0H hlF hlH hχb hspanP hfc (j := j) hjM.le f0 fj fr fM
  have hjp : j * p ≤ span χ.D * p := Nat.mul_le_mul_right p hjM.le
  have hp1 : 1 ≤ j * p := Nat.mul_pos (by omega) (by omega)
  have hws : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  have hincl := chart_source_incl hχ hF' PF v hFeq CF IF hFb (j * p) ⟨j, hj1, hjM, rfl⟩ hws
  obtain ⟨i1, i2, i3, i4⟩ := hincl
  exact ⟨⟨Prof.properPaddedInverse PF, hm ▸ Prof.properPaddedInverse PH, CF, IF, CH, IH, hFb, hH,
    h0F, h0H, hlF, hlH, hχb, hws, a1, a2, a3, a4, a5, a6, b1, b2, b3, b4, b5, b6, i1, i2, i3, i4,
    hp1⟩, rfl, rfl⟩

end SkewRestorationClock.Cell
