/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DirectFreeHeads.lean (cited tensor)
import SkewRestorationTensor.ExceptionalHeadObservations
import SkewRestorationTensor.GaugedHeadFlags
import SkewRestorationTensor.LemCellProved
import SkewRestorationClock.Grid.NonribbonPrivateInduction
import SkewRestorationClock.Grid.TwoMarkNativeReflection
import SkewRestorationClock.Grid.TwoMarkNativeStop
import SkewRestorationClock.Grid.TwoMarkProjectionLists
import SkewRestorationClock.Grid.TwoMarkSinglyFreeSelected
import SkewRestorationClock.Grid.TwoMarkSpanningNative

/-!
# Literal native heads from the closed path

In the zero-corner case of `lem:free-heads`, the projected observations on both readings give
upper-triangular equality. Undoing the common gauge recovers the literal neutral flags.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Grid SkewRestorationClock.Cell SkewRestorationClock.Strip
  SkewRestorationClock.Ribbon SkewRestorationClock.Windows SkewRestorationClock.Domino
  SkewRestorationClock.Compensation SkewRestorationClock.Probes
  ExceptionalHeadObservations PowerSeries Matrix

/-- The forward head in a doubly free zero-corner pair is native to the supplied mark. The
exceptional interval is closed before the ratios are extended over the greatest free head. -/
theorem forward_native_of_zero_corner_trial {r p t r' j : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hD : ¬ IsRibbon χ.D) (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrialPrefixes PH ω p (span χ.D) t r' a D)
    (hj : ZeroCornerFree PH p ω.width (span χ.D) j) :
    FreeNative PH ω p (span χ.D) j := by
  obtain ⟨b, n, hb, hjn, hrun, hleft, hright⟩ := exists_zero_corner_interval hj
  obtain ⟨ref, data⟩ := upper_zero_of_selected_trial_interval hχ hch hD ih hS hspan rfl
    hω hper hwid hwin hw T hrun hleft hright
  obtain ⟨⟨cL, cR, -, -⟩, hrows⟩ := data j hb hjn
  let m := Prof.span PH
  let L := Prof.properPaddedInverse PH
  let U := unitU m L jtSeries
  let w := ω.width
  obtain ⟨hspF, _, _, hp, _⟩ := hχ.span_data hch
  have hs : m = span χ.D * p + w :=
    hspan.trans (Prof.span_cells.symm.trans (by simpa only [w, hwid] using hspF))
  have hmul := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj.2.1)
  rw [Nat.succ_mul] at hmul
  have hfit : j * p + w < m := by omega
  have hfit' : j * p + (w + 1) ≤ m + 1 := by omega
  have actual (d : ℕ) (e : Prof.span PH = d)
      (h : ∀ (i k : Fin (w + 1)), i ≤ k →
        pB d (castBoard PH e) (j * p) w i k =
          projOpOf ref.Z jtSeries (unitU d (castBoard PH e) jtSeries) i k) :
      ∀ (i k : Fin (w + 1)), i ≤ k → pB m L (j * p) w i k = projOpOf ref.Z jtSeries U i k := by
    subst d
    exact h
  have hup := actual _ hspan (fun i k hik => (hrows i k hik).1)
  have hblk : pB m L (j * p) w = projOpOf (blk L (j * p) (j * p) (w + 1)) jtSeries U :=
    blk_projOpOf L jtSeries U hfit' cL cR
  have hP := Prof.isPaddedInverse_properPaddedInverse (P := PH)
  have hU : constantCoeff U ≠ 0 := by
    rw [show U = unitU (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries from rfl,
      constantCoeff_unitU _ _ (hP.row_eq_zero 0 (Prof.properPadded_zero_notMem PH))]
    exact one_ne_zero
  have hZ := padded_inverse_eq_of_gauged_upper (show constantCoeff jtSeries ≠ 0 by
      rw [constantCoeff_jtSeries]; exact one_ne_zero) hU (isPaddedInverse_blk hP hfit' cL cR)
    ref.inverse (by rwa [hblk] at hup)
  have hlists := headLists_eq_of_projOpOf_eq PH (Nat.mul_pos hj.1 (by omega)) hfit cL cR
    ref.inverse (hblk.trans (congrArg (fun Z => projOpOf Z jtSeries U) hZ))
  apply freeNative_of_headLists hω hper hp hs hwin hj.1 hj.2.1
    (by simpa only [Nat.add_assoc] using cR)
  exact ⟨ref.cs, ref.s, ref.t, ref.R, ref.C, ref.base, ref.initial, ref.terminal,
    ref.slot.imp (hlists.trans ·) (hlists.trans ·)⟩

/-- A doubly free pair is native: nonzero corners use the spanning comparison, while zero
corners use the closed path, in each orientation. -/
theorem native_pair_of_doubly_free_trial {r p t r' j : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hD : ¬ IsRibbon χ.D) (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrialPrefixes PH ω p (span χ.D) t r' a D)
    (hj : 1 ≤ j) (hjM : j < span χ.D) (hf : IsDoublyFree PH p ω.width j) :
    FreeNative PH ω p (span χ.D) j ∧ FreeNative PH.rotate ω.rotate p (span χ.D) j := by
  obtain ⟨hspF, _, _, hp, _⟩ := hχ.span_data hch
  have hs : Prof.span PH = span χ.D * p + ω.width :=
    hspan.trans (Prof.span_cells.symm.trans (by simpa only [hwid] using hspF))
  have hspanK : span ω.E = p + χ.ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hper, hwid] at h
    exact_mod_cast h
  have hSch : cellSchur PH.cells = cellSchur PF.cells := by
    simpa only [cellSchur_cells] using hS.symm
  have cuts {k : ℕ} (hk : 1 ≤ k) (hkM : k < span χ.D) (hf' : IsDoublyFree PH p ω.width k) :
      HeadCuts PH p ω.width k := by
    have h := doubly_free_cuts_of_chart_mate ih hχ hch rfl hD PH.isConnectedSkew_cells hSch PH
      SkewGluing.translate_zero.symm hω hper hspanK hwin hk hkM (by rwa [← hwid])
    rwa [← hwid] at h
  obtain ⟨cP, cP', cM, cM'⟩ := cuts hj hjM hf
  by_cases hz : BothCornersZeroAt PH p ω.width j
  · let M := span χ.D
    have hj' : 1 ≤ M - j := by dsimp [M]; omega
    have hjM' : M - j < M := by dsimp [M]; omega
    have hrefl : M - (M - j) = j := by dsimp [M]; omega
    have hfr : IsDoublyFree PH p ω.width (M - j) :=
      ⟨(isFreeForward_rotate_iff hs hjM.le).mp hf.2,
        (isFreeForward_rotate_iff (M := M) hs hjM'.le).mpr (by simpa only [hrefl] using hf.1)⟩
    have hz' := reflect_zero_corners hs hjM.le ⟨cP, cP', cM, cM'⟩ (cuts hj' hjM' hfr) hz
    have forward {k : ℕ} (h : ZeroCornerFree PH p ω.width M k) :=
      forward_native_of_zero_corner_trial hχ hch hD ih hS hspan hω hper hwid hwin hw T h
    refine ⟨forward ⟨hj, hjM, hf, hz⟩, ?_⟩
    have h := freeNative_rotate PH hω hper (by omega) hs (cuts hj' hjM' hfr).1
      (forward ⟨hj', hjM', hfr, hz'⟩)
    change FreeNative PH.rotate ω.rotate p M (M - (M - j)) at h
    simpa only [hrefl] using h
  · have hjw : j * p + (ω.width + 1) ≤ Prof.span PH + 1 := by
      have := Nat.mul_le_mul_right p hjM.le
      omega
    have hbare :
        blk (Prof.properPaddedInverse PH) (j * p) (j * p) (ω.width + 1) 0 (Fin.last ω.width) ≠ 0 ∨
        blk (antiT (Prof.properPaddedInverse PH)) (j * p) (j * p) (ω.width + 1)
          0 (Fin.last ω.width) ≠ 0 := by
      by_contra! hc
      apply hz
      exact ⟨(corner_projOp_blk (properBoardPair PH).hL (properBoardPair PH).h0 hjw cP cP').trans
          hc.1,
        (corner_projOp_blk (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hjw cM
          cM').trans hc.2⟩
    obtain ⟨hP, hM, _⟩ := freeNative_pair_spanning_of_chart_twoMark hχ hch hS hω hper hwin
      hwid.symm hw hj hjM cP cP' cM cM' hbare
    exact ⟨hP, hM⟩

/-- The two trial ratios extend through the greatest head. A doubly free head uses the native
pair comparison; a covered head uses the whole-child extension. -/
theorem gridded_through_greatest_from_trace {r p t r' : ℕ} {PF PH : Profile (r + 1)}
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (hD : ¬ IsRibbon χ.D) (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrialPrefixes PH ω p (span χ.D) t r' a D) :
    let Q := ω.compose (trialOuter r' (span χ.D) a D)
    GriddedBelow p (t * p + ω.width + 1) (ratioP PH Q) ∧
      GriddedBelow p (t * p + ω.width + 1) (ratioM PH Q) := by
  classical
  obtain ⟨hspF, _, _, hp, _⟩ := hχ.span_data hch
  have hs : Prof.span PH = span χ.D * p + ω.width :=
    hspan.trans (Prof.span_cells.symm.trans (by simpa only [hwid] using hspF))
  obtain ⟨atop, htop⟩ := T.max_exists
  have htM : t < span χ.D := by
    have := largeComp_end_lt (by omega) hs htop
    omega
  by_cases htf : IsDoublyFree PH p ω.width t
  · obtain ⟨hnP, hnM⟩ := native_pair_of_doubly_free_trial hχ hch hD ih hS hspan hω hper hwid
      hwin hw T T.t_pos htM htf
    exact gridded_both_of_native_greatest PH hω hper hp (trialOuter_connected T.layout)
      (trialOuter_span T.layout) T.t_pos hnP hnM T.gridP T.gridM
  · refine lem_free_action_gridded_of_covered_layout_K hS hχ.1 hch hχ.2 hwid.symm rfl ih hω hper
      rfl hwin T.t_pos T.max_exists T.greatest T.layout T.childData T.children T.gridP T.gridM
      T.extendsP T.extendsM ?_
    by_cases hfP : IsFreeForward PH p ω.width t
    · exact Or.inr (Classical.not_not.mp (fun h => htf ⟨hfP, h⟩))
    · exact Or.inl (Classical.not_not.mp hfP)

/-- Any free head is native to the supplied mark, with restoration used only at smaller areas. -/
theorem free_native_of_marked_windows {r p j : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n) (hS : PF.schur = PH.schur)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : ω.width = χ.ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width) (hj : 1 ≤ j)
    (hjM : j < span χ.D) (hf : IsFreeForward PH p ω.width j) :
    FreeNative PH ω p (span χ.D) j := by
  classical
  have hch0 := hch
  obtain ⟨u, hu⟩ := hch0
  obtain ⟨A, B, h0, _, _, _, _, hl⟩ := chart_mate_posComp_of_not_ribbon hχ hu hS hD
  obtain ⟨t, r', a, D, T⟩ :=
    selectedTrialPrefixes_of_chart hS hχ.1 hch hχ.2 rfl ih hω hper hwid.symm hwin ⟨A, B, h0, hl⟩
  have hspan := span_eq_of_schur_eq' PH PF hS.symm
  by_cases hfT : IsFreeForward PH.rotate p ω.width j
  · exact (native_pair_of_doubly_free_trial hχ hch hD ih hS hspan hω hper hwid hwin hw
      T hj hjM ⟨hf, hfT⟩).1
  have hs : Prof.span PH = span χ.D * p + ω.width :=
    hspan.trans (Prof.span_cells.symm.trans (by simpa only [hwid] using (hχ.span_data hch).1))
  obtain ⟨hgP, hgM⟩ :=
    gridded_through_greatest_from_trace hχ hch hD ih hS hspan hω hper hwid hwin hw T
  obtain ⟨b, l, hL, hbj, hjl⟩ := Classical.not_not.mp hfT
  have hl' := T.greatest _ _ (Strip.largeComp_rotate hs hL).2
  have hbound : l * p + ω.width + 1 ≤ t * p + ω.width + 1 := by
    have := Nat.mul_le_mul_right p hl'
    omega
  exact (singly_free_native_of_selected_trial hχ hch hS hD ih hω hper hwid.symm hwin
    rfl T.trial hj hjM hf hL hbj hjl (hgP.mono hbound) (hgM.mono hbound)).1

/-- The cap-table form of `lem:free-heads`, using the direct exceptional-run trace at positive
width. The induction argument is only applied to proper charts at smaller areas. -/
theorem free_head_is_native_from_trace : FreeHeadIsNative := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hf r PH v hHv
  obtain ⟨q, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hs : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hq := profile_index_eq PF PH hs
  obtain rfl : q = r := by omega
  have hch := Cell.isChartOf_cells hF PF u hu
  have hcard : PF.cells.card = n := by rw [← hn, hu, card_translate]
  obtain ⟨-, ω, hω, hper, hKspan, hwinP⟩ :=
    privateCalibrationInputs_of_induction hs hχ.1 hch hχ.2 rfl hD (hcard ▸ ih)
      (fun hc A B h0 hl S k hk1 hk2 => by
        rcases Nat.eq_zero_or_pos χ.ω.width with hw0 | hw
        · refine admitsLegalMark_of_width_zero hw0 (connected_cellOf S hk1 hk2) ?_
          exact ((S.span_cellOf k hk2).trans (ite_eq_right (by omega))).trans (hc A B h0 hl)
        · exact cell_admission_from_literal PF.cells χ p hχ hch hD hw _ PF PH 0
            SkewGluing.translate_zero.symm hs.symm hc A B h0 hl S k hk1 hk2)
  have hwω : ω.width = χ.ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hper, hKspan] at h
    exact_mod_cast (by omega : (ω.width : ℤ) = χ.ω.width)
  have hfree : IsFreeForward PH p ω.width j := by
    rw [hwω]
    exact (isFreeForward_iff_no_largeMateComp PH hHv p χ.ω.width j).mpr hf
  rcases Nat.eq_zero_or_pos χ.ω.width with hw0 | hw
  · have hwinH : WindowsAgree p ω.E H := by
      rw [hHv]
      exact windowsAgree_translate_right PH.isConnectedSkew_cells.2.1 v hwinP
    have hAt := freeHeadAt_of_w0 ih hχ hF hn hD hH hS PH hHv hw0 hω hper
      (by simpa only [hw0] using hKspan) hwinH hj1 hjM (by simpa only [hwω, hw0] using hfree)
    exact neutral_lists_of_freeHeadAt hχ hF hD hH hS PH hHv hω hper hKspan hwinH hj1 hjM
      (by simpa only [hw0] using hAt)
  have hN := free_native_of_marked_windows hχ hch hD (hcard ▸ ih) hs hω hper hwω hwinP
    (hwω.symm ▸ hw) hj1 hjM hfree
  have hsp := span_mate_of_chart hχ hF hD hS PH v hHv
  have hsp' : Prof.span PH = span χ.D * p + ω.width := by rwa [hwω]
  obtain ⟨_, _, hM, hp, _⟩ := hχ.span_data hF
  obtain ⟨cs, s, b, R, C, hb, hI, hT⟩ := capIdentification_of_mark hω hper
    (by rwa [hwω]) hp PH.isConnectedSkew_cells (Prof.span_cells.trans hsp') (by omega) hwinP
  have hhead := neutral_lists_of_freeNative PH hω hper hp hsp' hwinP hb hI hT hN
  rw [hwω] at hI hT hhead
  exact ⟨cs, s, b, R, C, hb, hI, hT, hhead⟩

end SkewRestorationTensor
