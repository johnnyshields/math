/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairInitial.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairSrcRef
import SkewRestorationClock.Cell.PropAdmissionInd
import SkewRestorationClock.Cell.FreeStopIni
import SkewRestorationClock.Grid.EndCutsLt

/-!
# The initial blocks of the source and of the mate agree, in the frame of the board split

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`lem:free-stop`:
"the references `A_±` are the initial heads of the mate, and those of the source differ from them only in
the first row"), with `lem:windows`.

`initial_blocks_eq_of_windowsE`: for a chart source `F = translate u PF.cells` of pitch `p` and a mate `PH`
whose first and last `p`-diagonal windows are those of the inner (`WindowsAgree p χ.ω.E PH.cells`), the
principal blocks at `0` of the projections of the plain and of the turned proper boards agree on the source
and on the mate.  The word hypotheses of `Cell.hini_of_window_words` are produced from the windows (the
`left` branch of `wordsEither_of_windows`), the four cuts at `w + 1` from `chart_source_end_cuts_of_lt`
(for the mate, and for the source against itself).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Cell

theorem initial_blocks_eq_of_windowsE {F : Diagram} {χ : Chart} {p w M' : ℕ}
    (hχp : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {r : ℕ} (PF PH : Profile (r + 1))
    {u : ℤ × ℤ} (hFu : F = translate u PF.cells) (hS : PF.schur = PH.schur)
    (hwid : χ.ω.width = w) (hM' : span χ.D = M' + 1)
    (hE : WindowsAgree p χ.ω.E PH.cells) (hspan : Prof.span PH = Prof.span PF) :
    Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) 0 0 (w + 1) =
      Operators.blk (projOp (Prof.span PF) (castBoard PH hspan) jtSeries) 0 0 (w + 1) ∧
    Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) 0 0
        (w + 1) =
      Operators.blk (projOp (Prof.span PF) (antiT (castBoard PH hspan)) jtSeries) 0 0 (w + 1) := by
  classical
  subst hwid
  set w := χ.ω.width with hwdef
  obtain ⟨hχ, hper⟩ := hχp
  have hch : χ.IsChartOf PF.cells := isChartOf_cells hF PF u hFu
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := hper
  have hwp' : χ.ω.width < p := hwp
  have hsP₁ : p ≤ span PF.cells := by
    rw [hspF]
    have := Nat.mul_le_mul_right p (show 1 ≤ span χ.D by omega)
    rw [one_mul] at this
    omega
  have hsP₂ : p ≤ span PH.cells := by
    have e : span PH.cells = span PF.cells :=
      (Prof.span_cells (P := PH)).trans (hspan.trans (Prof.span_cells (P := PF)).symm)
    rw [e]; exact hsP₁
  obtain ⟨t, ht⟩ := hch
  have hY := windowsAgree_composite_inner (p := p) hω hχ.1 hωp ht
  obtain ⟨a, b⟩ := wordsFL_of_windowsAgree (Profile.isConnectedSkew_cells PF)
    (Profile.isConnectedSkew_cells PH) hwp' hsP₁ hsP₂ (hY.trans hE)
  have hb : ∀ j, j ≤ w → wordX PF.cells (Prof.span PF - j) = wordX PH.cells (Prof.span PH - j) ∧
      wordY PF.cells (Prof.span PF - j) = wordY PH.cells (Prof.span PH - j) := fun j hj => by
    have := b j hj
    rwa [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
  have ha : ∀ j, j ≤ w → wordX PF.cells j = wordX PH.cells j ∧ wordY PF.cells j = wordY PH.cells j :=
    fun j hj => a j hj
  have hch' : χ.IsChartOf PF.cells := ⟨t, ht⟩
  have hN : SkewGluing.span PF.cells = (M' + 1) * p + w := by
    rw [hspF, hM']
  have hcutsF := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PF) (rfl : PF.schur = PF.schur)
    hχ hch' hper rfl hp2 (by omega) hwp' hN
  have hcutsH := Grid.chart_source_end_cuts_of_lt (P₁ := PF) (P₂ := PH) hS hχ hch' hper rfl hp2
    (by omega) hwp' hN
  have hwle : w ≤ Prof.span PF := by
    have : Prof.span PF = (M' + 1) * p + w := (Prof.span_cells (P := PF)).symm.trans hN
    omega
  have cH : IsCut (castBoard PH hspan) (w + 1) := by
    unfold castBoard
    exact (isCut_cast hspan _ _).mpr hcutsH.1.1
  have cHT : IsCut (antiT (castBoard PH hspan)) (w + 1) := by
    unfold castBoard
    rw [antiT_cast hspan]
    exact (isCut_cast hspan _ _).mpr hcutsH.1.2
  exact hini_of_window_words PF PH hspan hwle hcutsF.1.1 hcutsF.1.2 cH cHT ha hb

end SkewRestorationClock.Compensation
