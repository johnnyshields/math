/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkSettleGreatest.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkGreatestFree
import SkewRestorationClock.Grid.TwoMarkCutRun

/-! A doubly free greatest head followed by a zero-corner run and a covered stop is settled
using only strict area induction, the full driver, and the covered stop comparisons. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Words SkewRestorationClock.Windows PowerSeries Matrix

set_option maxHeartbeats 1000000 in
/-- Settling the doubly free greatest head in both readings when the first obstruction is a
covered stop. The reference and stop data are on the same actual boards as the full driver. -/
theorem greatest_free_native_of_covered_run {r p t k a : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hD : ¬ IsRibbon χ.D) (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwω : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells)
    (ht : 1 ≤ t) (htk : t < k) (hk : k < span χ.D) (hL : LargeComp PH p χ.ω.width a t)
    (hrun : ∀ j, t ≤ j → j < k →
      IsDoublyFree PH p χ.ω.width j ∧ BothCornersZeroAt PH p χ.ω.width j)
    {cs : AttachCase} {s b : ℕ} {R C : Finset ℕ} (hbase : IsBase cs s b R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s b R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) = slotHead cs s b R C 1 0)
    {L₀ L₁ L_A : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField}
    {C₀ I₀ C₁ I₁ C_A I_A : Finset (Fin (χ.ω.width + 1))}
    (hL₀ : IsPaddedInverse (mulMat χ.ω.width jtSeries) L₀ C₀ I₀)
    (hf₀ : (I₀.image Fin.val, C₀.image Fin.val) = slotHead cs s b R C 0 0)
    (hL₁ : IsPaddedInverse (mulMat χ.ω.width jtSeries) L₁ C₁ I₁)
    (hf₁ : (I₁.image Fin.val, C₁.image Fin.val) = slotHead cs s b R C 1 1)
    (hLA : IsPaddedInverse (mulMat χ.ω.width jtSeries) L_A C_A I_A)
    (hfA : (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s b R C 0 0 ∨
      (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s b R C 1 1)
    (hcA : L_A 0 (Fin.last χ.ω.width) = 0) :
    let w := χ.ω.width
    let m := Prof.span PF
    let LH := castBoard PH hspan
    let A := projOpOf L_A jtSeries (unitU m LH jtSeries)
    FullDriverAgrees (Prof.properPaddedInverse PF) LH p A (adj (gram w (bW m LH)) A) →
    NoLaterRows m w (k * p) LH → NoLaterRows m w (k * p) (antiT LH) →
    (RowEq (pB m LH (k * p) w) (pB m LH 0 w) ∨
      RowEq (pB m (antiT LH) (k * p) w) (pB m (antiT LH) 0 w)) →
    FreeNative PH ω p (span χ.D) t ∧ FreeNative PH.rotate ω.rotate p (span χ.D) t := by
  intro w m LH A hdriver hrowP hrowM hcov
  have hsch : cellSchur PH.cells = cellSchur PF.cells := by
    simpa only [cellSchur_cells] using hS.symm
  have hHv : PH.cells = translate 0 PH.cells := (translate_zero).symm
  obtain ⟨hsF, _, hM2, hp2, hwp⟩ := hχ.span_data hch
  have hsPF : Prof.span PF = span χ.D * p + χ.ω.width := Prof.span_cells.symm.trans hsF
  have hsPH : Prof.span PH = span χ.D * p + χ.ω.width := hspan.trans hsPF
  have hsω : span ω.E = p + χ.ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hper, hwω] at h
    exact_mod_cast h
  have hcuts := fun j hj1 hjM hf =>
    doubly_free_cuts_of_chart_mate ih hχ hch rfl hD PH.isConnectedSkew_cells hsch PH hHv
      hω hper hsω hwin (j := j) hj1 hjM hf
  have hDF := (hrun t le_rfl htk).1
  have haP := free_action_at_special_head_of_chart ih hχ hch rfl hD PH.isConnectedSkew_cells
    hsch PH hHv hω hper hwω hwin hL (Or.inr rfl) hDF.1
  obtain ⟨devP, devM⟩ := headDev_zero_of_doubly_free_run hχ.1 hχ.2 hch hS hspan hsPF hp2 hwp
    rfl rfl ht htk hk hcuts hrun hbase hI hT hL₀ hf₀ hL₁ hf₁ hLA hfA hcA haP
    hdriver hrowP hrowM hcov
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  have hsF' : span PF.cells = (M' + 1) * p + χ.ω.width := by rw [hsF, hM']
  obtain ⟨⟨cp0, cm0⟩, _, _, ⟨cpM, cmM⟩⟩ := chart_source_end_cuts_of_lt hS hχ.1 hch hχ.2 rfl
    hp2 (by omega) hwp hsF'
  rw [← hM'] at cpM cmM
  obtain ⟨cp, cp', cm, cm'⟩ := hcuts t ht (by omega) hDF
  have hwinR : WindowsAgree p ω.rotate.E PH.rotate.cells := by
    obtain ⟨v, hv⟩ := rotate_mate_cells PH hHv
    have hH := isConnectedSkew_rotate PH.isConnectedSkew_cells
    have h := windowsAgree_translate_right (Y := ω.rotate.E) hH.2.1 (-v)
      (windowsAgree_rotate hω.1.1 PH.isConnectedSkew_cells hwin)
    rwa [hv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at h
  have hschR : cellSchur PH.rotate.cells = cellSchur PF.cells := by
    simpa only [cellSchur_cells, Profile.schur_rotate] using hS.symm
  have hωR := MarkedInner.isLegal_rotate hω
  have hperR := (MarkedInner.period_rotate ω).trans hper
  have hwR := (MarkedInner.width_rotate ω).trans hwω
  have haM := free_action_at_special_head_of_chart ih hχ hch rfl hD PH.rotate.isConnectedSkew_cells
    hschR PH.rotate (show PH.rotate.cells = translate 0 PH.rotate.cells by rw [translate_zero])
    hωR hperR hwR hwinR (largeComp_rotate' hsPH hL).2 (Or.inr rfl) hDF.2
  have htM : t < span χ.D := by omega
  have hpPH : Prof.span PH = span χ.D * p + ω.width := by rw [hwω]; exact hsPH
  have hpPHR : Prof.span PH.rotate = span χ.D * p + ω.rotate.width := by
    rw [Domino.span_rotate_eq, hwR]; exact hsPH
  have hcp0 : IsCut (Prof.properPaddedInverse PH) (ω.width + 1) := by rw [hwω]; exact cp0
  have hcp' : IsCut (Prof.properPaddedInverse PH) (t * p + (ω.width + 1)) := by rw [hwω]; exact cp'
  have haP' : FreeHeadActionTied PH p (span χ.D) t ω.width := by rw [hwω]; exact haP
  have hdevP : Cell.headDev (Prof.properPaddedInverse PH) p ω.width t = 0 := by rw [hwω]; exact devP
  have hcm0 : IsCut (Prof.properPaddedInverse PH.rotate) (ω.rotate.width + 1) := by
    rw [hwR]; exact (isCut_rotate_iff PH _).2 cm0
  have hcm' : IsCut (Prof.properPaddedInverse PH.rotate) (t * p + (ω.rotate.width + 1)) := by
    rw [hwR]; exact (isCut_rotate_iff PH _).2 cm'
  have haM' : FreeHeadActionTied PH.rotate p (span χ.D) t ω.rotate.width := by rw [hwR]; exact haM
  have hdevM : Cell.headDev (Prof.properPaddedInverse PH.rotate) p ω.rotate.width t = 0 := by
    rw [hwR]; exact devM
  exact ⟨freeNative_of_tied_action_and_rows PH hω hper hp2 hpPH hwin ht htM
      hcp0 cpM cp hcp' haP' hdevP,
    freeNative_of_tied_action_and_rows PH.rotate hωR hperR hp2 hpPHR hwinR ht htM
      hcm0 ((isCut_rotate_iff PH _).2 cmM) ((isCut_rotate_iff PH _).2 cm) hcm' haM' hdevM⟩

end SkewRestorationClock.Grid
