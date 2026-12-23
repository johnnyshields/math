/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairCoveredTurned.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairCoveredAll
import SkewRestorationClock.Compensation.Comp2FreeHeadInstance
import SkewRestorationClock.Grid.FreeActionPairedAuto

/-!
# The covered-opposite clause from the turned deviation, and the zero-corner clause

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»:
"a free head opposite a covered one is native: subtract the native positive rows of the covered one
from the observed sum".

* `CoveredTurnedDev`: the covered head, that is the row-deleted deviation of the turned reading at
  the index `j`, vanishes under the hypotheses of the clause.
* `coveredOppositeDevAll_of_turned`: `CoveredOppositeDevAll` from `CoveredTurnedDev`, with no
  condition on the corner (paired sum of the two readings, and the vanishing deviation of the two
  source heads).
* `zeroCorner_projCorners`: at plain cuts and a zero plain board corner both projection corners of
  `FreeZeroCornerDev` vanish (the turned one is the same board entry).
* `coveredOppositeDevZeroFree_of_freeZero`: the zero-corner clause with the added hypothesis that no
  large mate component covers `j`, from `FreeZeroCornerDev`.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid

/-- **The covered head is native**: the row-deleted deviation of the turned reading at the index
`j` vanishes at a head `j` of a Schur mate of a chart source with the windows of the mark, the two
cuts of the free square at `j`, and a mirror window that is not a free square. -/
def CoveredTurnedDev : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0

/-- **The corner-free covered-opposite clause from the covered head.**  The paired sum of the two
readings is the same for the source and the mate, the two source heads have vanishing row deviation,
and the covered turned head has; hence the plain mate head has, whatever its corner. -/
theorem coveredOppositeDevAll_of_turned (hT : CoveredTurnedDev) : CoveredOppositeDevAll := by
  classical
  intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM c1 c2 hmir
  subst hwid
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hu
  have hspH := span_mate_of_chart hχ hF hD hS PH v hHv
  have hmm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS')
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hw0 : 0 < Prof.span PF := by
    rw [← hmm, hspH, hM']
    have : 1 ≤ p := by omega
    nlinarith
  obtain ⟨hs, hs'⟩ := source_headDev_zero (P₁ := PF) hχ.1 hχ.2 hch hj1 (by omega)
  exact headDev_zero_of_pairedSum (pairedSumAt_of_profiles hS' hmm hw0 p _ 0)
    (pairedSumAt_of_profiles hS' hmm hw0 p _ j) hs hs'
    (hT F χ p hχ hF hD H hH hS hwin PH v hHv rfl hM' j hj1 hjM c1 c2 hmir)

/-- **Both projection corners of `FreeZeroCornerDev` vanish from the plain board corner.**  At plain
cuts the plain projection corner and the turned projection corner at `M' + 1 - j` are the one board
entry at the window `j p`. -/
theorem zeroCorner_projCorners {r p w M' j : ℕ} (PH : Profile (r + 1))
    (hsp : Prof.span PH = (M' + 1) * p + w) (hjM : j < M' + 1) (hp : w < p)
    (c1 : IsCut (Prof.properPaddedInverse PH) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)))
    (hz : blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0) :
    blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries) (j * p) (j * p)
        (w + 1) 0 (Fin.last w) = 0 ∧
      blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
        ((M' + 1 - j) * p) ((M' + 1 - j) * p) (w + 1) 0 (Fin.last w) = 0 := by
  have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have hjp1 : (j + 1) * p ≤ (M' + 1) * p := Nat.mul_le_mul_right p (by omega)
  have hjp2 : (j + 1) * p = j * p + p := by ring
  have hwinB : j * p + (w + 1) ≤ Prof.span PH + 1 := by omega
  have hwinT : (M' + 1 - j) * p + (w + 1) ≤ Prof.span PH + 1 := by omega
  obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp (by omega) c1 c2
  refine ⟨?_, ?_⟩
  · rw [corner_projOp_blk (properBoardPair PH).hL (properBoardPair PH).h0 hwinB c1 c2]; exact hz
  · rw [corner_projOp_blk (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hwinT t1 t2,
      corner_blk_antiT (a := j * p) (by omega)]
    exact hz

/-- The zero-corner clause with the hypothesis that no large mate component covers the head. -/
def CoveredOppositeDevZeroFree : Prop :=
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    WindowsAgree p χ.ω.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (∀ a l, Domino.LargeMateComp H p w a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

/-- **The zero-corner clause from `FreeZeroCornerDev`**, when no large mate component covers `j`.
The covered mirror is not used: both projection corners are the plain board corner. -/
theorem coveredOppositeDevZeroFree_of_freeZero (hZ : FreeZeroCornerDev) :
    CoveredOppositeDevZeroFree := by
  intro F χ p hχ hF hD H hH hS hwin r PH v hHv w hwid M' hM' j hj1 hjM hfree c1 c2 _ hz
  subst hwid
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨z1, z2⟩ := zeroCorner_projCorners PH hsp hjM hwp c1 c2 hz
  exact hZ F χ p hχ hF hD H hH hS PH v hHv hM' j hj1 hjM hfree c1 c2 z1 z2

end SkewRestorationClock.Compensation
