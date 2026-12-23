/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Operators.Tied2CasesGen4
import SkewRestorationClock.Compensation.Comp2InclDiff
import SkewRestorationClock.Compensation.Comp2PairChartRun

/-!
# The unit signature in `lem:unique-end`

The unit comparison gives initial inclusion at every internal head. The projection difference
then has only its first row, so the row-deleted deviation has zero diagonal.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Cell Matrix PowerSeries

set_option maxHeartbeats 1200000 in
-- Both orientations of the unit comparison carry transported profile selections.
/-- A unique largest unit in a nonspanning ribbon chart gives zero row-deleted deviation at
every internal head of its mate. -/
theorem unique_end_unit_headDev_zero {F : Diagram} {χ : Chart} {p r : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) (hD : IsRibbon χ.D)
    (PF PH : Profile (r + 1)) (v : ℤ × ℤ) (hFeq : F = translate v PF.cells)
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) (hw : 0 < χ.ω.width)
    (hnosp : ∀ j, 1 ≤ j → j < span χ.D →
      blk (hm ▸ Prof.properPaddedInverse PH) (j * p) (j * p) (χ.ω.width + 1)
        0 (Fin.last χ.ω.width) = 0 ∧
      blk (antiT (hm ▸ Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1)
        0 (Fin.last χ.ω.width) = 0)
    {t : ℕ} (ht1 : 1 ≤ t) (ht : t < span χ.D)
    (hno : ¬ HasPosSig (Prof.properPaddedInverse PF) (t * p) χ.ω.width ∧
      ¬ HasPosSig (antiT (Prof.properPaddedInverse PF)) (t * p) χ.ω.width)
    (hone : startInd (startsColor (properBoardPair PF).e 1) p t 0 +
      startInd (startsColor (turnPair (properBoardPair PF).e) 1) p t 0 = 1) :
    ∀ j, 1 ≤ j → j < span χ.D → headDev (castBoard PH hm) p χ.ω.width j = 0 := by
  classical
  let B := properBoardPair PF
  obtain ⟨CH, IH, eH, hH, h0H, _, heH, hwH⟩ := castBoardPair PH hm
  obtain ⟨R⟩ := rotBoards_nonempty PF PH hS hm
  obtain ⟨hspanF, _, hM, hp, hwp⟩ := hχ.span_data hF
  have hspanP : Prof.span PF = span χ.D * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    exact (Prof.span_cells (P := PF)).symm
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hwz : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by omega
  have hall : ∀ j, 1 ≤ j → j < M' + 1 → ∀ hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1,
      Incl χ.ω.width (j * p) hwz hws (Finset.univ.image (Prof.properCol PH))
        (Finset.univ.image (Prof.properRow PH)) := by
    by_cases hor : t * p ∈ startsColor B.e 1
    · exact (ribbonSelIncl_unit_flip_free hχ hF hD PF PH v hFeq hS hm hw hM' hwz hnosp
        B.hL B.e B.he B.hweak ht1 ht hno hone hor R.hF R.hH R.eF R.eH
        R.heF R.hwF R.heH R.hwH).1
    · exact (ribbonSelIncl_unit_branch_free hχ hF hD PF PH v hFeq hS hm hw hM' hwz hnosp
        B.hL hH B.e eH B.he B.hweak heH hwH ht1 ht hno hone hor).1
  intro j hj1 hjM
  have hmul := Nat.mul_le_mul_right p hjM.le
  have hwin : j * p + (χ.ω.width + 1) ≤ Prof.span PF + 1 := by omega
  obtain ⟨hC, hI⟩ := natSet_sel_cast hm (Prof.isPaddedInverse_properPaddedInverse PH) hH
  have hinc : Incl χ.ω.width (j * p) (by omega) hwin CH IH :=
    incl_of_natSet_eq hwz (by omega) (by omega) hwin hC.symm hI.symm
      (hall j hj1 (by omega) (by omega))
  obtain ⟨_, _, _, cutsH, _⟩ := chart_cut_families hχ hF hD PF PH v hFeq hS
  have hc0 := (cutsH (0 * p) ⟨0, Nat.zero_le _, rfl⟩).2
  simp only [zero_mul, zero_add] at hc0
  have hj := cutsH (j * p) ⟨j, hjM.le, rfl⟩
  exact headDev_zero_of_incl hH h0H (by omega) hwin hc0 hj.1 hj.2 hinc

end SkewRestorationClock.Operators
