/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/HiniChartFirst.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.HiniRot
import SkewRestorationClock.Compensation.Comp2PairInitial

/-!
# The initial blocks of a chart source and a Schur mate from the first `w + 1` words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:free-stop`: "On the source only first-row modifications occur") and «Whole components and the
two end windows» (`lem:windows`).

`hiniBlocks_of_chart_first`: for a chart source and a Schur mate, the initial blocks of the two
reads of the source and of the mate agree when the first `w + 1` words do.  The cuts at `w + 1` of
the source (against itself) and of the mate come from `chart_source_end_cuts_of_lt`, and the turned
block follows from the plain one by the common paired sum (`hiniBlocks_of_first_words`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- **The initial blocks of source and mate from the first `w + 1` words**, for a chart source. -/
theorem hiniBlocks_of_chart_first {r p w : ℕ} {P₁ P₂ : Profile (r + 1)} (hS : P₁.schur = P₂.schur)
    {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells) (hper : χ.period = p)
    (hwid : χ.ω.width = w) (hwF : FirstWords w P₁ P₂) :
    HiniBlocks P₁ P₂ (span_eq_of_schur_eq' P₂ P₁ hS.symm) w := by
  classical
  have hspan : Prof.span P₂ = Prof.span P₁ := span_eq_of_schur_eq' P₂ P₁ hS.symm
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hwid] at hwp hspF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  rw [hM'] at hspF hM2
  have hN : SkewGluing.span P₁.cells = (M' + 1) * p + w := hspF
  have hcutsF := Grid.chart_source_end_cuts_of_lt (P₁ := P₁) (P₂ := P₁) (rfl : P₁.schur = P₁.schur)
    hχ hch hper hwid hp2 (by omega) hwp hN
  have hcutsH := Grid.chart_source_end_cuts_of_lt (P₁ := P₁) (P₂ := P₂) hS hχ hch hper hwid hp2
    (by omega) hwp hN
  have hsp : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  have hwle : w ≤ Prof.span P₁ := by omega
  have hw0 : 0 < Prof.span P₁ := by
    have : p ≤ (M' + 1) * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  have cH : IsCut (castBoard P₂ hspan) (w + 1) := by
    unfold castBoard
    exact (Compensation.isCut_cast hspan _ _).mpr hcutsH.1.1
  exact hiniBlocks_of_first_words P₁ P₂ hS hspan hw0 hwle hcutsF.1.1 cH hwF

end SkewRestorationClock.Cell
