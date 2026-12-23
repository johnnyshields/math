/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkSettleTrial.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkGreatestCovered
import SkewRestorationClock.Grid.TwoMarkGreatestRestore
import SkewRestorationClock.Grid.TwoMarkSpanningNative
import SkewRestorationClock.Grid.TwoMarkFirstDriver

/-! The greatest-head dichotomy on one selected chart trial. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Compensation SkewRestorationClock.Words SkewRestorationClock.Windows
  SkewRestorationClock.Strip SkewRestorationClock.Domino SkewRestorationClock.Probes

set_option maxHeartbeats 1000000 in
/-- Both ratios of the selected trial extend through the greatest head. If it is covered in
one reading, use that reading first. If both readings are free, separate spanning and
zero corners. Only the zero-corner case needs the first compensated driver. -/
theorem gridded_through_greatest_of_selected_trial {r p t r' : ℕ}
    {PF PH : Profile (r + 1)} {χ : Chart} (hχ : IsProperLegalOfPitch χ p)
    (hch : χ.IsChartOf PF.cells) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n) (hS : PF.schur = PH.schur)
    (hspan : Prof.span PH = Prof.span PF) {ω : MarkedInner} (hω : ω.IsLegal)
    (hper : ω.period = p) (hwid : χ.ω.width = ω.width) (hwin : WindowsAgree p ω.E PH.cells)
    (hw : 0 < ω.width) {a : ℕ → ℕ} {D : ℕ → Diagram}
    (T : SelectedTrialPrefixes PH ω p (span χ.D) t r' a D) :
    GriddedBelow p (t * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter r' (span χ.D) a D))) ∧
      GriddedBelow p (t * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter r' (span χ.D) a D))) := by
  classical
  let w := χ.ω.width
  by_cases hP : IsFreeForward PH p ω.width t
  · by_cases hM : IsFreeForward PH.rotate p ω.width t
    · have hf : IsDoublyFree PH p w t := by
        change IsDoublyFree PH p χ.ω.width t
        rw [hwid]
        exact ⟨hP, hM⟩
      obtain ⟨hsF, _, _, hp2, _⟩ := hχ.span_data hch
      have hspPH : Prof.span PH = span χ.D * p + ω.width :=
        hspan.trans (Prof.span_cells.symm.trans (by simpa only [hwid] using hsF))
      obtain ⟨a₀, hL⟩ := T.max_exists
      have htM : t < span χ.D := by
        have := largeComp_end_lt (by omega) hspPH hL
        omega
      have hu : PF.cells = translate 0 PF.cells := translate_zero.symm
      have hv : PH.cells = translate 0 PH.cells := translate_zero.symm
      have hsch : cellSchur PH.cells = cellSchur PF.cells := by
        simpa only [cellSchur_cells] using hS.symm
      have hKspan : span ω.E = p + χ.ω.width := by
        have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
        rw [hper, ← hwid] at h
        exact_mod_cast h
      obtain ⟨cp, cp', ck, ck'⟩ := doubly_free_cuts_of_chart_mate ih hχ hch rfl hD
        PH.isConnectedSkew_cells hsch PH hv hω hper hKspan hwin T.t_pos htM hf
      have hjlen : t * p + (w + 1) ≤ Prof.span PH + 1 := by
        have := Nat.mul_le_mul_right p htM.le
        rw [← hwid] at hspPH
        omega
      by_cases hz : BothCornersZeroAt PH p w t
      · obtain ⟨cs, s, b, R, C, hb, hI, hT, hBoth, Z, CZ, IZ, hZ, hfZ, hzZ⟩ :=
          neutral_reference_of_zero_pair hχ hch PF PH hS hu hω hper hwid.symm hwin
            (by simpa only [hwid] using hw) T.t_pos htM hjlen cp cp' ck ck' hz
        have hsPF : Prof.span PF = span χ.D * p + χ.ω.width := Prof.span_cells.symm.trans hsF
        have driver_at_width (w' : ℕ) (hww : w' = ω.width)
            (hI' : headLists (wordX PH.cells) (wordY PH.cells) p w' 0 = slotHead cs s b R C 0 1)
            (hT' : headLists (wordX PH.cells) (wordY PH.cells) p w' (span χ.D) = slotHead cs s b R C 1 0)
            (hBoth' : ∀ x : ℤ, (x = 0 ∨ x = 1) →
              ∃ (Z' : Matrix (Fin (w' + 1)) (Fin (w' + 1)) LambdaField)
                (CZ' IZ' : Finset (Fin (w' + 1))), IsPaddedInverse (mulMat w' jtSeries) Z' CZ' IZ' ∧
                  (IZ'.image Fin.val, CZ'.image Fin.val) = slotHead cs s b R C x x)
            {Z' : Matrix (Fin (w' + 1)) (Fin (w' + 1)) LambdaField}
            {CZ' IZ' : Finset (Fin (w' + 1))} (hZ' : IsPaddedInverse (mulMat w' jtSeries) Z' CZ' IZ')
            (hfZ' : (IZ'.image Fin.val, CZ'.image Fin.val) = slotHead cs s b R C 0 0 ∨
              (IZ'.image Fin.val, CZ'.image Fin.val) = slotHead cs s b R C 1 1) :
            let L := Cell.castBoard PH hspan
            let A := projOpOf Z' jtSeries (unitU (Prof.span PF) L jtSeries)
            FullDriverAgrees (Prof.properPaddedInverse PF) L p A (adj (gram w' (bW (Prof.span PF) L)) A) := by
          subst w'
          exact full_driver_agrees_of_trial_prefixes hχ.1 hχ.2 hch hS hspan hsPF rfl ih hω hper
            hwid.symm hwin T (Or.inl ⟨hP, hM⟩) hb hI' hT' hBoth' hZ' hfZ'
        have hdriver := driver_at_width χ.ω.width hwid hI hT hBoth hZ hfZ
        exact (greatest_zero_native_and_gridded_of_trial hχ hch hD ih hS hspan hω hper hwid hwin hw T
          (by simpa only [← hwid] using And.intro hf hz) hb hI hT hBoth hZ hfZ hzZ hdriver).2.2
      · have hcorner :
            blk (Prof.properPaddedInverse PH) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
            blk (antiT (Prof.properPaddedInverse PH)) (t * p) (t * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
          by_contra! hc
          apply hz
          refine ⟨?_, ?_⟩
          · rw [corner_projOp_blk (properBoardPair PH).hL (properBoardPair PH).h0 hjlen cp cp']
            exact hc.1
          · rw [corner_projOp_blk (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hjlen ck ck']
            exact hc.2
        change
          blk (Prof.properPaddedInverse PH) (t * p) (t * p) (χ.ω.width + 1)
              0 (Fin.last χ.ω.width) ≠ 0 ∨
            blk (antiT (Prof.properPaddedInverse PH)) (t * p) (t * p) (χ.ω.width + 1)
              0 (Fin.last χ.ω.width) ≠ 0 at hcorner
        rw [hwid] at hcorner
        obtain ⟨hnP, hnM, _⟩ := freeNative_pair_spanning_of_chart_twoMark hχ hch hS hω hper hwin hwid hw
          T.t_pos htM cp (by simpa only [hwid] using cp') ck (by simpa only [hwid] using ck') hcorner
        exact gridded_both_of_native_greatest PH hω hper hp2 (trialOuter_connected T.layout)
          (trialOuter_span T.layout) T.t_pos hnP hnM T.gridP T.gridM
    · exact lem_free_action_gridded_of_covered_layout_K hS hχ.1 hch hχ.2 hwid rfl ih hω hper rfl
        hwin T.t_pos T.max_exists T.greatest T.layout T.childData T.children T.gridP T.gridM
        T.extendsP T.extendsM (Or.inr (Classical.not_not.mp hM))
  · exact lem_free_action_gridded_of_covered_layout_K hS hχ.1 hch hχ.2 hwid rfl ih hω hper rfl
      hwin T.t_pos T.max_exists T.greatest T.layout T.childData T.children T.gridP T.gridM
      T.extendsP T.extendsM (Or.inl (Classical.not_not.mp hP))

end SkewRestorationClock.Grid
