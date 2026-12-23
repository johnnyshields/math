/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkGreatestStop.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkCoveredStopPair
import SkewRestorationClock.Grid.TwoMarkSpanningStop
import SkewRestorationClock.Grid.TwoMarkTrialPrefixes

/-! A greatest doubly free zero-corner head has a first covered or spanning stop.
The covered branch uses the original calibrated trial, without extending its ratios through S. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Windows

set_option maxHeartbeats 1000000 in
/-- Select the first obstruction and supply the stop row triple on the actual two mate boards. -/
theorem greatest_zero_run_stop_of_trial {r p M t r' : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n) (hS : PF.schur = PH.schur)
    (hspan : Prof.span PH = Prof.span PF) (hspD : span χ.D = M)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : χ.ω.width = ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrialPrefixes PH ω p M t r' a D)
    (ht : IsDoublyFree PH p ω.width t ∧ BothCornersZeroAt PH p ω.width t) :
    let m := Prof.span PF
    let w := ω.width
    let L := castBoard PH hspan
    ∃ k, t < k ∧ k < M ∧
      (∀ j, t ≤ j → j < k → IsDoublyFree PH p w j ∧ BothCornersZeroAt PH p w j) ∧
      NoLaterRows m w (k * p) L ∧ NoLaterRows m w (k * p) (antiT L) ∧
      (RowEq (pB m L (k * p) w) (pB m L 0 w) ∨
        RowEq (pB m (antiT L) (k * p) w) (pB m (antiT L) 0 w)) := by
  intro m w L
  obtain ⟨hspanF, _, _, hp2, hwp⟩ := hχ.span_data hch
  rw [hspD, hwid] at hspanF
  have hp : 0 < p := by omega
  have hwp' : w < p := by simpa only [hwid] using hwp
  have hspPH : Prof.span PH = M * p + w := hspan.trans (Prof.span_cells.symm.trans hspanF)
  have hsch : cellSchur PH.cells = cellSchur PF.cells := by simpa only [cellSchur_cells] using hS.symm
  have htr (P : Profile (r + 1)) : P.cells = translate 0 P.cells := translate_zero.symm
  have hKspan : span ω.E = p + χ.ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hper, ← hwid] at h
    exact_mod_cast h
  obtain ⟨b, hlarge⟩ := T.max_exists
  let Q : ℕ → Prop := fun j => IsDoublyFree PH p w j ∧ BothCornersZeroAt PH p w j
  obtain ⟨k, htk, hkM, hbad, hrun⟩ :=
    exists_first_stop_at_greatest hp hspPH hlarge (Q := Q) (fun _ h => h.1) ht
  refine ⟨k, htk, hkM, hrun, ?_⟩
  have hpred : IsDoublyFree PH p w (k - 1) := (hrun _ (by omega) (by omega)).1
  have hpK : 1 ≤ k := by have := T.t_pos; omega
  have hP (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (hf : IsFreeForward PH p w j) :
      IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) := by
    have := freeHeadCuts_of_chart_mate ih hχ hch rfl hD PH.isConnectedSkew_cells hsch PH (htr PH)
      hω hper hKspan hwin hj (by rwa [hspD]) (by simpa only [hwid] using hf)
    simpa only [hwid] using this
  have hM (hf : IsFreeForward PH.rotate p w k) :
      IsCut (antiT (Prof.properPaddedInverse PH)) (k * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) (k * p + (w + 1)) := by
    have hf' := (isFreeForward_rotate_iff hspPH hkM.le).mp hf
    obtain ⟨h1, h2⟩ := hP (M - k) (by omega) (by omega) hf'
    have hadd : k * p + (M - k) * p = M * p := by
      rw [← Nat.add_mul, show k + (M - k) = M by omega]
    refine ⟨Ribbon.isCut_antiT_of _ (by omega) ?_, Ribbon.isCut_antiT_of _ (by omega) ?_⟩
    · rwa [show Prof.span PH + 1 - k * p = (M - k) * p + (w + 1) by omega]
    · rwa [show Prof.span PH + 1 - (k * p + (w + 1)) = (M - k) * p by omega]
  by_cases hfree : IsDoublyFree PH p w k
  · have hcorner : ¬ BothCornersZeroAt PH p w k := fun h => hbad ⟨hfree, h⟩
    obtain ⟨cP, cP'⟩ := hP k hpK hkM hfree.1
    obtain ⟨cM, cM'⟩ := hM hfree.2
    have hlen : k * p + (w + 1) ≤ Prof.span PH + 1 := by
      have := Nat.mul_le_mul_right p hkM.le
      omega
    have hrows := spanning_stop_rows_of_chart hχ hch hS hω hper hwid.symm hwin
      (by simpa only [hwid] using hw) hpK (by rwa [hspD]) (by simpa only [hwid] using hlen)
      cP (by simpa only [hwid] using cP') cM (by simpa only [hwid] using cM')
      (by simpa only [hwid] using hcorner)
    have hcast (m' : ℕ) (e : Prof.span PH = m') :
        let L' := castBoard PH e
        NoLaterRows m' w (k * p) L' ∧ NoLaterRows m' w (k * p) (antiT L') ∧
        (RowEq (pB m' L' (k * p) w) (pB m' L' 0 w) ∨
          RowEq (pB m' (antiT L') (k * p) w) (pB m' (antiT L') 0 w)) := by
      subst m'
      let P := Prof.properPaddedInverse PH
      change NoLaterRows (Prof.span PH) χ.ω.width (k * p) P ∧
        NoLaterRows (Prof.span PH) χ.ω.width (k * p) (antiT P) ∧
        (RowEq (pB (Prof.span PH) P (k * p) χ.ω.width) (pB (Prof.span PH) P 0 χ.ω.width) ∨
          RowEq (pB (Prof.span PH) (antiT P) (k * p) χ.ω.width)
            (pB (Prof.span PH) (antiT P) 0 χ.ω.width)) at hrows
      rw [hwid] at hrows
      exact hrows
    exact hcast m hspan
  · have hlow : p ≤ t * p + 1 := by
      have := Nat.mul_le_mul_right p T.t_pos
      omega
    exact covered_stop_pair_rows_of_selected_trial PH hspan hspPH hp hwp' hpK hkM hpred hfree
      T.trial (T.gridP.mono hlow) (T.gridM.mono hlow) (fun hf => (hP k hpK hkM hf).2)
      (fun hf => (hM hf).2)

end SkewRestorationClock.Grid
