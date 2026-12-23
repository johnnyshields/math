/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkGreatestRestore.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkGreatestStop
import SkewRestorationClock.Grid.TwoMarkSettleGreatest

/-! Restoration at a doubly free nonspanning greatest head on the literal selected trial. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Compensation SkewRestorationClock.Words SkewRestorationClock.Windows
  SkewRestorationClock.Strip SkewRestorationClock.Probes

set_option maxHeartbeats 1000000 in
/-- Given the neutral reference and full first-driver data, the doubly free zero-corner greatest
head is native in both reads and both ratios of its selected trial extend through `t*p+w`. -/
theorem greatest_zero_native_and_gridded_of_trial {r p t r' : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hD : ¬ IsRibbon χ.D) (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : χ.ω.width = ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrialPrefixes PH ω p (span χ.D) t r' a D)
    (ht : IsDoublyFree PH p ω.width t ∧ BothCornersZeroAt PH p ω.width t)
    {cs : AttachCase} {s b : ℕ} {R C : Finset ℕ} (hb : IsBase cs s b R C)
    (hI : headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s b R C 0 1)
    (hT : headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) = slotHead cs s b R C 1 0)
    (hBoth : ∀ x : ℤ, (x = 0 ∨ x = 1) →
      ∃ (Z : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField)
        (CZ IZ : Finset (Fin (χ.ω.width + 1))),
        IsPaddedInverse (mulMat χ.ω.width jtSeries) Z CZ IZ ∧
          (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s b R C x x)
    {L_A : Matrix (Fin (χ.ω.width + 1)) (Fin (χ.ω.width + 1)) LambdaField}
    {C_A I_A : Finset (Fin (χ.ω.width + 1))}
    (hLA : IsPaddedInverse (mulMat χ.ω.width jtSeries) L_A C_A I_A)
    (hfA : (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s b R C 0 0 ∨
      (I_A.image Fin.val, C_A.image Fin.val) = slotHead cs s b R C 1 1)
    (hcA : L_A 0 (Fin.last χ.ω.width) = 0) :
    let w := χ.ω.width
    let m := Prof.span PF
    let L := Cell.castBoard PH hspan
    let A := projOpOf L_A jtSeries (unitU m L jtSeries)
    FullDriverAgrees (Prof.properPaddedInverse PF) L p A (adj (gram w (bW m L)) A) →
    FreeNative PH ω p (span χ.D) t ∧ FreeNative PH.rotate ω.rotate p (span χ.D) t ∧
      GriddedBelow p (t * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter r' (span χ.D) a D))) ∧
      GriddedBelow p (t * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter r' (span χ.D) a D))) := by
  intro w m L A hdriver
  obtain ⟨k, htk, hkM, hrun, hrowsP, hrowsM, hcov⟩ :=
    greatest_zero_run_stop_of_trial hχ hch hD ih hS hspan rfl hω hper hwid hwin hw T ht
  obtain ⟨b₀, hL⟩ := T.max_exists
  obtain ⟨L₀, C₀, I₀, hL₀, hf₀⟩ := hBoth 0 (Or.inl rfl)
  obtain ⟨L₁, C₁, I₁, hL₁, hf₁⟩ := hBoth 1 (Or.inr rfl)
  have hrun' : ∀ j, t ≤ j → j < k →
      IsDoublyFree PH p χ.ω.width j ∧ BothCornersZeroAt PH p χ.ω.width j := by
    simpa only [hwid] using hrun
  have hL' : LargeComp PH p χ.ω.width b₀ t := by simpa only [hwid] using hL
  obtain ⟨hP, hM⟩ := greatest_free_native_of_covered_run hχ hch hD ih hS hspan hω hper hwid.symm hwin
    T.t_pos htk hkM hL' hrun' hb hI hT hL₀ hf₀ hL₁ hf₁ hLA hfA hcA hdriver
    (by simpa only [hwid] using hrowsP) (by simpa only [hwid] using hrowsM)
    (by
      change Cell.RowEq (pB m L (k * p) χ.ω.width) (pB m L 0 χ.ω.width) ∨
        Cell.RowEq (pB m (antiT L) (k * p) χ.ω.width) (pB m (antiT L) 0 χ.ω.width)
      rw [hwid]
      exact hcov)
  obtain ⟨_, _, _, hp, _⟩ := hχ.span_data hch
  exact ⟨hP, hM, gridded_both_of_native_greatest PH hω hper hp (trialOuter_connected T.layout)
    (trialOuter_span T.layout) T.t_pos hP hM T.gridP T.gridM⟩

end SkewRestorationClock.Grid
