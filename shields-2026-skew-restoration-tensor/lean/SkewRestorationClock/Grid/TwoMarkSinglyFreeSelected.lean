/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkSinglyFreeSelected.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkSinglyFree
import SkewRestorationClock.Grid.TwoMarkCalibratedTrial

/-! # Singly free heads on the selected calibrated trial -/

namespace SkewRestorationClock.Grid

open SkewGluing PowerSeries Matrix
  SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Ribbon
  SkewRestorationClock.Strip SkewRestorationClock.Probes

private structure NativeTrialFrame {m : ℕ}
    (L T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (Rp Rm : LambdaField⟦X⟧)
    (p w M : ℕ) : Prop where
  unitP : constantCoeff (unitU m T jtSeries) ≠ 0
  unitM : constantCoeff (unitU m (antiT T) jtSeries) ≠ 0
  constP : constantCoeff Rp = 1
  constM : constantCoeff Rm = 1
  gaugeP : unitU m L jtSeries = Rp * unitU m T jtSeries
  gaugeM : unitU m (antiT L) jtSeries = Rm * unitU m (antiT T) jtSeries
  initialP : pB m T 0 w = pB m L 0 w
  initialM : pB m (antiT T) 0 w = pB m (antiT L) 0 w
  rows : ∀ j, 1 ≤ j → j < M → Cell.headDev T p w j = 0 ∧ Cell.headDev (antiT T) p w j = 0
  noLater : ∀ j < M, NoLaterRows m w (j * p) T ∧ NoLaterRows m w (j * p) (antiT T)

private noncomputable def reindexTrial {m n : ℕ} (e : m = n)
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField := e ▸ T

private theorem flip_native_trial_frame {m n p w M : ℕ} (e : n = m)
    {L T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {L' : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField}
    (hL : reindexTrial e L' = antiT L) {Rp Rm : LambdaField⟦X⟧}
    (F : NativeTrialFrame L T Rp Rm p w M) :
    NativeTrialFrame L' (reindexTrial e.symm (antiT T)) Rm Rp p w M := by
  subst n
  change L' = antiT L at hL
  subst L'
  refine ⟨F.unitM, ?_, F.constM, F.constP, F.gaugeM, ?_, F.initialM, ?_, ?_, ?_⟩
  · simpa only [reindexTrial, Operators.antiT_antiT] using F.unitP
  · simpa only [reindexTrial, Operators.antiT_antiT] using F.gaugeP
  · simpa only [reindexTrial, Operators.antiT_antiT] using F.initialP
  · intro j hj hjM
    simpa only [reindexTrial, Operators.antiT_antiT] using (F.rows j hj hjM).symm
  · intro j hjM
    simpa only [reindexTrial, Operators.antiT_antiT] using (F.noLater j hjM).symm

private theorem flip_trial_comparison {m n p w M : ℕ} (e : n = m)
    {L T : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {L' : Matrix (Fin (n + 1)) (Fin (n + 1)) LambdaField}
    (hL : reindexTrial e L' = antiT L) {Rp Rm : LambdaField⟦X⟧} {large : ℕ → ℕ → Prop}
    (F : TrialReadComparison L T Rp Rm p w M large) :
    TrialReadComparison (antiT L') (antiT (reindexTrial e.symm (antiT T))) Rp Rm p w M large := by
  subst n
  change L' = antiT L at hL
  subst L'
  simpa only [reindexTrial, Operators.antiT_antiT] using F

private theorem selected_trial_native_frame {r p M rT : ℕ} (PH : Profile (r + 1)) {ω : MarkedInner}
    {a : ℕ → ℕ} {D : ℕ → Diagram} (hT : SelectedTrial PH ω p M rT a D) :
    NativeTrialFrame (Prof.properPaddedInverse PH) hT.board
      (ratioP PH (ω.compose (trialOuter rT M a D))) (ratioM PH (ω.compose (trialOuter rT M a D)))
      p ω.width M := by
  let Q := trialProf ω rT M a D
  let T := hT.board
  let B := ω.compose (trialOuter rT M a D)
  obtain ⟨eU, eV⟩ := unitU_pair_cast_board Q hT.span_eq
  obtain ⟨hU, hV⟩ := unitU_pair_ne_zero (Prof.isPaddedInverse_properPaddedInverse Q)
    (Prof.properPadded_zero_notMem Q) (Prof.properPadded_last_notMem Q)
  have eU' : unitU (Prof.span PH) T jtSeries = diagU B := eU
  have eV' : unitU (Prof.span PH) (antiT T) jtSeries =
      unitU (Prof.span Q) (antiT (bdL B)) jtSeries := eV
  have hUT : constantCoeff (unitU (Prof.span PH) T jtSeries) ≠ 0 := by
    exact eU.symm ▸ hU
  have hVT : constantCoeff (unitU (Prof.span PH) (antiT T) jtSeries) ≠ 0 := by
    exact eV.symm ▸ hV
  refine ⟨hUT, hVT, ratio_p_const PH, ratio_m_const PH B, ?_, ?_, hT.initialP.symm,
    hT.initialM.symm, hT.headDev, hT.noLater⟩
  · change unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries =
      ratioP PH B * unitU (Prof.span PH) T jtSeries
    unfold ratioP
    rw [← eU', mul_assoc, PowerSeries.inv_mul_cancel _ hUT, mul_one]
  · change unitU (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries =
      ratioM PH B * unitU (Prof.span PH) (antiT T) jtSeries
    unfold ratioM
    change _ = (_ * (unitU (Prof.span Q) (antiT (bdL B)) jtSeries)⁻¹) * _
    rw [← eV', mul_assoc, PowerSeries.inv_mul_cancel _ hVT, mul_one]

private def NativeWithLists {r : ℕ} (PH : Profile (r + 1)) (ω : MarkedInner) (p M j : ℕ) : Prop :=
  FreeNative PH ω p M j ∧
    ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), CapTie PH p ω.width M cs s t R C ∧
      (headLists (wordX PH.cells) (wordY PH.cells) p ω.width j = slotHead cs s t R C 0 0 ∨
       headLists (wordX PH.cells) (wordY PH.cells) p ω.width j = slotHead cs s t R C 1 1)

set_option maxHeartbeats 800000 in
private theorem singly_free_native_of_oriented_trial {r p M j b l : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p)
    (hw : χ.ω.width = ω.width) (hwin : WindowsAgree p ω.E PH.cells) (hM : span χ.D = M)
    {T : Matrix (Fin (Prof.span PH + 1)) (Fin (Prof.span PH + 1)) LambdaField}
    {Rp Rm : LambdaField⟦X⟧} (F : NativeTrialFrame (Prof.properPaddedInverse PH) T Rp Rm p ω.width M)
    (hC : TrialReadComparison (antiT (Prof.properPaddedInverse PH)) (antiT T) Rm Rp
      p ω.width M (LargeComp PH.rotate p ω.width))
    (hj1 : 1 ≤ j) (hjM : j < M) (hfree : IsFreeForward PH p ω.width j)
    (hcov : LargeComp PH.rotate p ω.width b l) (hba : b ≤ j) (hja : j ≤ b + l)
    (hgP : GriddedBelow p (l * p + ω.width + 1) Rp)
    (hgM : GriddedBelow p (l * p + ω.width + 1) Rm) : NativeWithLists PH ω p M j := by
  obtain ⟨hsp, _, hM2, hp2, hwp⟩ := hχ.span_data hch
  rw [hw] at hwp
  have hspF : Prof.span PF = M * p + ω.width := by
    rw [hM, hw] at hsp
    exact Prof.span_cells.symm.trans hsp
  have hm : Prof.span PH = Prof.span PF := span_eq_of_schur_eq' PH PF hS.symm
  have hspH := hm.trans hspF
  have hKspan : span ω.E = p + ω.width := by
    have h := hω.1.span_eq
    rw [hper] at h
    exact_mod_cast h
  have hc := freeHeadCuts_of_chart_mate ih hχ hch rfl hD PH.isConnectedSkew_cells
    (by rw [cellSchur_cells, cellSchur_cells]; exact hS.symm) PH (v := 0)
    (by rw [SkewGluing.translate_zero]) hω hper (by rwa [hw]) hwin hj1
    (by rwa [hM]) (by rwa [hw])
  rw [hw] at hc
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  obtain ⟨⟨e0, e0'⟩, _, _, ⟨eM, _⟩⟩ := chart_source_end_cuts_of_lt (M' := M')
    hS hχ.1 hch hχ.2 hw hp2 (by omega) hwp (by rw [← hM']; exact Prof.span_cells.trans hspF)
  rw [← hM'] at eM
  obtain ⟨cs, s, t, R, C, hcap⟩ :
      ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), CapTie PH p ω.width M cs s t R C :=
    capIdentification_of_mark_bdd hω hper hKspan hp2 PH.isConnectedSkew_cells
      (Prof.span_cells.trans hspH) (by omega) hwin
  have hlist := singly_free_native_lists_of_gridded_whole hχ hch hS hw hM hspF hm hj1 hjM e0 e0' eM
    hc.1 hc.2 hcap F.unitP F.unitM F.initialP F.initialM F.rows
    (F.noLater (M - j) (by omega)).1 hcov hba hja F.constP F.constM
    hgP hgM F.gaugeP F.gaugeM (hC.covered b l hcov (hgM.mono (by omega)))
    (by simpa only [Operators.antiT_antiT] using hC.formulas)
    (by
      have hstrip := hC.strip
      change StripBounds (projOp (Prof.span PH) (antiT T) jtSeries)
        (kOp (antiT T) (unitU (Prof.span PH) (antiT T) jtSeries)
          (unitU (Prof.span PH) (antiT (antiT T)) jtSeries)) p ω.width M at hstrip
      rw [Operators.antiT_antiT] at hstrip
      exact hstrip)
  exact ⟨freeNative_of_headLists hω hper hp2 hspH hwin hj1 hjM (by simpa [Nat.add_assoc] using hc.2)
    ⟨cs, s, t, R, C, hcap.1, hcap.2.1, hcap.2.2.1, hlist⟩, cs, s, t, R, C, hcap, hlist⟩

/-- The forward free head opposite a covered turned head is native after both ratios of the
selected trial are gridded through the covering interval. -/
theorem singly_free_native_of_selected_trial {r p M j b l rT : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p)
    (hw : χ.ω.width = ω.width) (hwin : WindowsAgree p ω.E PH.cells) (hM : span χ.D = M)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (hT : SelectedTrial PH ω p M rT a D)
    (hj1 : 1 ≤ j) (hjM : j < M) (hfree : IsFreeForward PH p ω.width j)
    (hcov : LargeComp PH.rotate p ω.width b l) (hba : b ≤ j) (hja : j ≤ b + l)
    (hgP : GriddedBelow p (l * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter rT M a D))))
    (hgM : GriddedBelow p (l * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter rT M a D)))) :
    FreeNative PH ω p M j ∧
      ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), CapTie PH p ω.width M cs s t R C ∧
        (headLists (wordX PH.cells) (wordY PH.cells) p ω.width j = slotHead cs s t R C 0 0 ∨
         headLists (wordX PH.cells) (wordY PH.cells) p ω.width j = slotHead cs s t R C 1 1) :=
  singly_free_native_of_oriented_trial hχ hch hS hD ih hω hper hw hwin hM
    (selected_trial_native_frame PH hT) hT.turned hj1 hjM hfree hcov hba hja hgP hgM

set_option maxHeartbeats 800000 in
/-- The turned free head opposite a covered forward head is native. Use the half-turn of the
very same selected trial board and swap its original ratios, without a second calibration.
Both heads are evaluated at index `j` in their respective reads. -/
theorem singly_free_turned_native_of_selected_trial {r p M j b l rT : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p)
    (hw : χ.ω.width = ω.width) (hwin : WindowsAgree p ω.E PH.cells) (hM : span χ.D = M)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (hT : SelectedTrial PH ω p M rT a D)
    (hj1 : 1 ≤ j) (hjM : j < M) (hfree : IsFreeForward PH.rotate p ω.width j)
    (hcov : LargeComp PH p ω.width b l) (hba : b ≤ j) (hja : j ≤ b + l)
    (hgP : GriddedBelow p (l * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter rT M a D))))
    (hgM : GriddedBelow p (l * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter rT M a D)))) :
    FreeNative PH.rotate ω.rotate p M j ∧
      ∃ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), CapTie PH.rotate p ω.rotate.width M cs s t R C ∧
        (headLists (wordX PH.rotate.cells) (wordY PH.rotate.cells) p ω.rotate.width j =
            slotHead cs s t R C 0 0 ∨
         headLists (wordX PH.rotate.cells) (wordY PH.rotate.cells) p ω.rotate.width j =
            slotHead cs s t R C 1 1) := by
  have hS' : PF.schur = PH.rotate.schur := by rwa [Profile.schur_rotate]
  have hwin' : WindowsAgree p ω.rotate.E PH.rotate.cells := by
    have h := windowsAgree_rotate hω.1.1 PH.isConnectedSkew_cells hwin
    obtain ⟨u, hu⟩ := rotate_mate_cells PH (H := PH.cells) (v := 0) (by rw [translate_zero])
    have h' := Domino.windowsAgree_translate_right
      (isConnectedSkew_rotate PH.isConnectedSkew_cells).2.1 (-u) h
    rwa [hu, translate_translate_eq, neg_add_cancel, translate_zero] at h'
  have hrot := Domino.span_rotate_eq PH
  have hL : reindexTrial hrot (Prof.properPaddedInverse PH.rotate) =
      antiT (Prof.properPaddedInverse PH) := properPaddedInverse_rotate PH
  have hF := flip_native_trial_frame hrot hL (selected_trial_native_frame PH hT)
  have hC := flip_trial_comparison hrot hL hT.forward
  have ew := MarkedInner.width_rotate ω
  exact singly_free_native_of_oriented_trial hχ hch hS' hD ih (MarkedInner.isLegal_rotate hω)
    ((MarkedInner.period_rotate ω).trans hper) (hw.trans ew.symm) hwin' hM
    (by simpa only [ew] using hF) (by simpa only [ew, Profile.rotate_rotate] using hC)
    hj1 hjM (by simpa only [ew] using hfree) (by simpa only [ew, Profile.rotate_rotate] using hcov)
    hba hja (by simpa only [ew] using hgM) (by simpa only [ew] using hgP)

end SkewRestorationClock.Grid
