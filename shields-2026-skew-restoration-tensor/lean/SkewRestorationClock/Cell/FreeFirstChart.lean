/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstChart.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeFirstSetting
import SkewRestorationClock.Grid.EndCutsLt
import SkewRestorationClock.Grid.FreeFirstCutsChart
import SkewRestorationClock.Probes.ParentCutsGeneric
import SkewRestorationClock.Domino.ChartLargeHeights
import SkewRestorationClock.Windows.BordersWinRotateChild
import SkewRestorationClock.Windows.BordersWinRotateChain
import SkewRibbonPeriod.ClassQuotient.Reassociation

/-!
# `eq:free-first` at a chart source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`): "Free heads have their two actual cuts. [...] In any read with first internal
head free, `B_1^σ|_{R_0} = T_σ|_{R_0}`."

For a proper legal chart source `P₁` of pitch `p`, width `w < p` and outer `D` of span `M' + 1`, and
any Schur mate `P₂`:

* `chart_mate_cuts`: the mate's board has the cuts at `w + 1`, at `p` and at `p + w + 1`, the last
  from the heights `H_D(1) = H_D(M' - 1) = 1` of the outer (the cut of the plain read at the end of
  the first head transfers from the cuts of the source in both reads); `free_heads_heights` is the
  converse for the two free heads.
* `freeFirst_chart_source`: `eq:free-first` in the plus read for a `Setting` of a cell prime of the
  mate (`s = p + w`) with the first internal head free (no large component covers the head `1`: the
  first occurrence opens beyond `2 p`).  The cuts of the free head are those of `chart_mate_cuts`
  and the windows are those of `lem:windows` for the source `ω ∘ D`
  (`Probes.windows_of_chart_source`, `Domino.chart_largeHeights`).  The inputs left are the paired
  end equality of the mate board and `SourceHeadSums`, the head sums of the source borders.
* `freeFirst_chart_source_turn`: the minus read, the plus read of the half-turned profiles.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries

/-- **The cuts of the mate's board at the first head of a chart source.** -/
theorem chart_mate_cuts {r p w M' : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1) :
    (IsCut (Prof.properPaddedInverse P₂) (w + 1) ∧
        IsCut (antiT (Prof.properPaddedInverse P₂)) (w + 1)) ∧
      IsCut (Prof.properPaddedInverse P₂) p ∧
      IsCut (antiT (Prof.properPaddedInverse P₂)) p ∧
      IsCut (Prof.properPaddedInverse P₂) (p + (w + 1)) := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  rw [hwid] at hwp
  have hN : SkewGluing.span P₁.cells = (M' + 1) * p + w := hspF
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  obtain ⟨⟨e1, e2⟩, ⟨e3, e4⟩, -⟩ :=
    chart_source_end_cuts_of_lt hS hχ hch hper hwid hp2 hM1 hw hN
  obtain ⟨hDM, -, -, -, hfacts⟩ :=
    chart_facts P₁.isConnectedSkew_cells hχ hch hper hwid hp2 (by omega : 2 ≤ M' + 1) hw hN
  have a1 := hfacts 1 (by omega)
  have a2 := hfacts (M' - 1) (by omega)
  have hhc1 : heightB P₁.cells (p + w) = 1 := by
    have := a1.1.symm.trans hh1
    rwa [one_mul] at this
  have hMp : (M' + 1) * p = M' * p + p := by ring
  have hM'p : 1 ≤ M' * p := Nat.mul_pos (by omega) (by omega)
  have hhc2 : heightB P₁.cells (M' * p - 1) = 1 := by
    have h1 := a2.2.1.symm.trans (a2.1.symm.trans hh)
    rwa [show (M' - 1 + 1) * p - 1 = M' * p - 1 by rw [Nat.sub_add_cancel hM1]] at h1
  have c1 : IsCut (Prof.properPaddedInverse P₁) (p + (w + 1)) :=
    isCut_properPadded P₁ (by omega) (by omega)
      (by rw [show p + (w + 1) - 1 = p + w by omega]; exact hhc1)
  have c2 : IsCut (Prof.properPaddedInverse P₁) (M' * p) :=
    isCut_properPadded P₁ hM'p (by omega) hhc2
  have c3 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)) :=
    isCut_antiT_of _ (by rw [show Prof.span P₁ + 1 - (p + (w + 1)) = M' * p by omega]; exact c2)
  exact ⟨⟨e1, e2⟩, e3, e4, (Probes.mate_cuts_of_source_cuts P₁ P₂ hS c1 c3).1⟩


/-- **`eq:free-first` at a chart source, the plus read.**  `P₁` is the profile of a proper legal chart
of pitch `p`, width `w < p` and outer `D` of span `M' + 1`, `P₂` a Schur mate, `St` the `Setting` of
a cell prime of the mate (`s = p + w`), and the first internal head of the mate is free.  The heights
`H_D(1) = H_D(M' - 1) = 1` of the outer are the cuts of the free head (`chart_mate_cuts`); the
windows are `lem:windows` for the source `ω ∘ D` (`windows_of_chart_source`).  The inputs left are
the paired end equality of the mate board and `SourceHeadSums`. -/
theorem freeFirst_chart_source {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1)
    (St : Setting p w s f P₁ P₂) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂ p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    (hpaired : ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1)) -
        adj (gram w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries))
          (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) *ᵥ x))
    (hsrcSums : SourceHeadSums St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p (w + 1) *ᵥ
        x =
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hM, hwid] at hspF
  have hN : SkewGluing.span P₁.cells = (M' + 1) * p + w := hspF
  have hspan : Prof.span P₁ = (M' + 1) * p + w := (Prof.span_cells (P := P₁)).symm.trans hN
  obtain ⟨⟨cM, cMT⟩, cF1, cF1T, cF2⟩ := chart_mate_cuts hS hχ hch hper hwid hM hM1 hw hh1 hh
  have hspan2 : Prof.span P₂ = Prof.span P₁ := by
    have h1 := span_eq_of_cellSchur_eq P₁.isConnectedSkew_cells P₂.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS)
    rw [Prof.span_cells (P := P₁), Prof.span_cells (P := P₂)] at h1
    exact h1.symm
  have hpM : p ≤ (M' + 1) * p := Nat.le_mul_of_pos_left p (by omega)
  have cFR : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ + 1 - p) :=
    isCut_of_antiT _ (by omega) (by rwa [show Prof.span P₂ + 1 - (Prof.span P₂ + 1 - p) = p by
      omega])
  have hps : p ≤ s := by omega
  have hLH := Domino.chart_largeHeights (χ := χ) (p := p) ⟨hχ, hper⟩ (v := hch.choose)
    hch.choose_spec
  have hWAall := Probes.windows_of_chart_source St hχ hch hper hwid hp2 (by omega : 2 ≤ M' + 1) hw
    hps hN hLH (t := 1) le_rfl (by rw [hwid]; omega)
  have hWA : WindowsAgree p (compProfile (St.O₂.flags.comp 0 St.O₂.r_pos)).cells P₂.cells := by
    have := hWAall 1 St.O₂.r_pos
    simpa only [Setting.cellOf, St.O₂.r_pos, dite_true] using this
  -- the first head is free: the first occurrence opens beyond `2 p`
  have hmatch := St.matchingC
  have hr := St.O₂.r_pos
  have hcomp := St.O₂.flags.comp 0 hr
  have he : St.O₂.e 0 = St.O₂.a 1 + s := St.O₂.e_eq 0 hr
  obtain ⟨q, hq⟩ : ∃ q, St.O₂.a 1 = q * p := by
    obtain ⟨q, hq'⟩ := Int.natCast_dvd_natCast.mp (hmatch.2.2 1 hr)
    exact ⟨q, by rw [hq', mul_comm]⟩
  have hlc : LargeComp P₂ p w q 1 := by
    refine ⟨St.O₂.a 1, St.O₂.e 0, hcomp, by omega, hq, ?_⟩
    rw [he]; nlinarith
  have hq2 := largeComp_opening_ge_two rfl hfree hlc
  have hsa : s < St.O₂.a 1 := by rw [hq]; nlinarith
  exact freeFirst_of_setting St hs.symm hw hsa hWA cM cMT cF1 cFR cF2 hpaired hsrcSums


/-- **`eq:free-first` at a chart source, the minus read.**  The read `σ = -1` of the mate is the
plus read of the half-turn: the same statement for the half-turned profiles `P₁.rotate`,
`P₂.rotate`, the half-turned chart `χ.rotate` (its outer `D` reflected, so that the two height
conditions `H_D(1) = H_D(M' - 1) = 1` are exchanged) and a `Setting` of the half-turned profiles.
The first internal head of the half-turn is free exactly when the last internal head of the mate is
free. -/
theorem freeFirst_chart_source_turn {r p w M' s : ℕ} {f : Lambda} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hM : span χ.D = M' + 1) (hM1 : 1 ≤ M')
    (hw : w < p) (hh1 : heightB χ.D 1 = 1) (hh : heightB χ.D (M' - 1) = 1)
    (St : Setting p w s f P₁.rotate P₂.rotate) (hs : s = p + w)
    (hfree : ¬ ∃ a l, LargeComp P₂.rotate p w a l ∧ a ≤ 1 ∧ 1 ≤ a + l)
    (hpaired : ∀ x, rhoRow w (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
        jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
              jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
            jtSeries) (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1)) -
        adj (gram w (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries))
          (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
              jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
            jtSeries) (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1))) *ᵥ x))
    (hsrcSums : SourceHeadSums St
      (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
      (Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂.rotate)
          (antiT (Prof.properPaddedInverse P₂.rotate)) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate)
        jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          p p (w + 1) *ᵥ x =
        Operators.blk (projOp (Prof.span P₂.rotate) (Prof.properPaddedInverse P₂.rotate) jtSeries)
          (Prof.span P₂.rotate - w) (Prof.span P₂.rotate - w) (w + 1) *ᵥ x := by
  have hD : IsConnectedSkew χ.D := hχ.1
  have hch' : χ.rotate.IsChartOf P₁.rotate.cells := by
    obtain ⟨t, ht⟩ := SkewRibbonPeriod.Chart.isChartOf_rotate hχ hch
    exact ⟨(((r + 1 : ℕ) : ℤ), P₁.xi 0 + ((r + 1 : ℕ) : ℤ) - 1) + t, by
      rw [Profile.cells_rotate, ht, translate_translate_eq]⟩
  have hspD : span (SkewGluing.rotate χ.D) = M' + 1 := by rw [span_rotate]; exact hM
  refine freeFirst_chart_source (χ := χ.rotate) (M' := M') (by rw [Profile.schur_rotate, Profile.schur_rotate]; exact hS)
    hχ.rotate hch' hper ((MarkedInner.width_rotate χ.ω).trans hwid) hspD hM1 hw ?_ ?_ St hs hfree hpaired
    hsrcSums
  · show heightB (SkewGluing.rotate χ.D) 1 = 1
    rw [heightB_rotate_eq hD (by omega), hM, show M' + 1 - 1 - 1 = M' - 1 by omega]
    exact hh
  · show heightB (SkewGluing.rotate χ.D) (M' - 1) = 1
    rw [heightB_rotate_eq hD (by omega), hM, show M' + 1 - 1 - (M' - 1) = 1 by omega]
    exact hh1

end SkewRestorationClock.Cell
