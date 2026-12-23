/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkFirstRows.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkCalibratedTrial
import SkewRestorationClock.Strip.BoardRows
import SkewRestorationClock.Grid.FreeActionPairedDev
import SkewRestorationClock.Compensation.Comp2PairRunBoards
import SkewRestorationClock.Compensation.Comp2PairChartRun
import SkewRestorationClock.Ribbon.EdgeCommon

/-! Once both ratios are gridded through the first internal head, its positive rows are those
of the selected trial in both readings, whether the mate's first head is covered or free. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Strip
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Probes
  PowerSeries Matrix

private theorem first_headDev_of_gridded_unit {m p w : ℕ}
    {L T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I CT IT : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hT : IsPaddedInverse (mulMat m jtSeries) T CT IT)
    (h0L : (0 : Fin (m + 1)) ∉ C) (h0T : (0 : Fin (m + 1)) ∉ CT)
    (hlL : Fin.last m ∉ I) (hlT : Fin.last m ∉ IT)
    (hp : 0 < p) (hwp : w < p) (hbound : p + w ≤ m)
    {R : LambdaField⟦X⟧} (hR0 : constantCoeff R = 1)
    (hrel : unitU m L jtSeries = R * unitU m T jtSeries)
    (hg : GriddedBelow p (p + w + 1) R)
    (hini : pB m L 0 w = pB m T 0 w) (hz : Cell.headDev T p w 1 = 0) :
    Cell.headDev L p w 1 = 0 := by
  obtain ⟨l, hl⟩ := (griddedBelow_iff hp.ne').mp hg
  have hl0 : coeff 0 l = 1 := by
    simpa only [coeff_zero_eq_constantCoeff_apply, constantCoeff_expand, hR0] using
      (hl 0 (by omega)).symm
  have hstrip : ∀ n < p + w + 1, coeff n (unitU m L jtSeries) =
      coeff n (unitU m T jtSeries * gridExpand p l) := by
    intro n hn
    rw [hrel, mul_comm R, gridExpand_eq_expand hp.ne']
    exact ((AgreeBelow.refl (p + w + 1) _).mul hl) n hn
  rw [headDev_zero_iff_rows] at hz ⊢
  intro i hi k
  have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)
  have hnd : ¬ p ∣ p + (i : ℕ) := fun hd => by
    have hdi := (Nat.dvd_add_right (dvd_refl p)).mp hd
    have := Nat.le_of_dvd hpos hdi
    have := i.2
    omega
  have hi_le : p + (i : ℕ) ≤ m := by have := i.2; omega
  have hk_le : p + (k : ℕ) ≤ m := by have := k.2; omega
  have he := ext_proj_row_agree h0L h0T hL hT hlL hlT le_rfl hp hl0 hstrip
    (i := p + i) (k := p + k) (by have := i.2; omega) hi_le hnd (by omega) hk_le
  have hrow : pB m L (1 * p) w i k = pB m T (1 * p) w i k := by
    change Operators.ext (projOp m L jtSeries) ((1 * p) + i) ((1 * p) + k) =
      Operators.ext (projOp m T jtSeries) ((1 * p) + i) ((1 * p) + k)
    simpa only [one_mul] using he
  have hinit := congrFun (congrFun hini i) k
  rw [Matrix.sub_apply]
  change pB m L (1 * p) w i k - pB m L 0 w i k = 0
  rw [hrow, hinit]
  exact hz i hi k

/-- The two zero row-deleted deviations at `J₁`, from the ratio grids of the same calibrated
trial. At that head the grid support only has to reach `p+w`. -/
theorem first_headDev_pair_of_gridded_trial {r p M r' : ℕ} (PH : Profile (r + 1))
    {ω : MarkedInner} {a : ℕ → ℕ} {D : ℕ → Diagram}
    (T : SelectedTrial PH ω p M r' a D) (hp : 0 < p) (hwp : ω.width < p) (hM : 1 < M)
    (hsp : Prof.span PH = M * p + ω.width)
    (hgP : GriddedBelow p (p + ω.width + 1) (ratioP PH (ω.compose (trialOuter r' M a D))))
    (hgM : GriddedBelow p (p + ω.width + 1) (ratioM PH (ω.compose (trialOuter r' M a D)))) :
    Cell.headDev (Prof.properPaddedInverse PH) p ω.width 1 = 0 ∧
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p ω.width 1 = 0 := by
  set Q := trialProf ω r' M a D
  let L := Prof.properPaddedInverse PH
  let LT := T.board
  let m := Prof.span PH
  let B := ω.compose (trialOuter r' M a D)
  have htU (m' : ℕ) (e : Prof.span Q = m') : unitU m' (castBoard Q e) jtSeries = diagU B := by
    subst m'
    rfl
  have htV (m' : ℕ) (e : Prof.span Q = m') :
      unitU m' (antiT (castBoard Q e)) jtSeries =
        unitU (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries := by
    subst m'
    rfl
  have htU' : unitU m LT jtSeries = diagU B := htU m T.span_eq
  have htV' : unitU m (antiT LT) jtSeries =
      unitU (Prof.span (cellProfile B).2) (antiT (bdL B)) jtSeries := htV m T.span_eq
  obtain ⟨_, _, _, hLT, h0T, hlT, _, _⟩ := castBoardPair Q T.span_eq
  obtain ⟨hLTr, h0Tr, hlTr⟩ := Ribbon.board_antiT hLT h0T hlT
  have hL := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have h0 := Prof.properPadded_zero_notMem PH
  have hl := Prof.properPadded_last_notMem PH
  obtain ⟨hLr, h0r, hlr⟩ := Ribbon.board_antiT hL h0 hl
  have hU : constantCoeff (unitU m LT jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hLT.row_eq_zero 0 h0T)]; exact one_ne_zero
  have hV : constantCoeff (unitU m (antiT LT) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hLTr.row_eq_zero 0 h0Tr)]; exact one_ne_zero
  have hrelP : unitU m L jtSeries = ratioP PH B * unitU m LT jtSeries := by
    unfold ratioP
    rw [← htU', mul_assoc, PowerSeries.inv_mul_cancel _ hU, mul_one]
  have hrelM : unitU m (antiT L) jtSeries = ratioM PH B * unitU m (antiT LT) jtSeries := by
    unfold ratioM
    rw [← htV', mul_assoc, PowerSeries.inv_mul_cancel _ hV, mul_one]
  have hbound : p + ω.width ≤ m := by
    have hmul := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
    rw [one_mul] at hmul
    exact Nat.add_le_add_right hmul _ |>.trans_eq hsp.symm
  obtain ⟨hdP, hdM⟩ := T.headDev 1 le_rfl hM
  exact ⟨first_headDev_of_gridded_unit hL hLT h0 h0T hl hlT hp hwp hbound (ratio_p_const PH)
      hrelP hgP T.initialP hdP,
    first_headDev_of_gridded_unit hLr hLTr h0r h0Tr hlr hlTr hp hwp hbound (ratio_m_const PH B)
      hrelM hgM T.initialM hdM⟩

end SkewRestorationClock.Grid
