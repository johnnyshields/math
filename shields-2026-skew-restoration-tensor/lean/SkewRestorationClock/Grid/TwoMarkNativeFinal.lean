/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkNativeFinal.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkSettleTrial
import SkewRestorationClock.Grid.TwoMarkSinglyFreeSelected
import SkewRestorationClock.Grid.TwoMarkFirstRows
import SkewRestorationClock.Grid.TwoMarkBoundaryNative
import SkewRestorationClock.Grid.TwoMarkNativeAction
import SkewRestorationClock.Grid.TwoMarkSpanningStop
import SkewRestorationClock.Grid.TwoMarkProjectionLists

/-! The native heads of a nonribbon chart mate, after the two-mark calibration and entering run. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Probes SkewRestorationClock.Strip SkewRestorationClock.Words
  SkewRestorationClock.Windows PowerSeries Matrix

private def NativeInFreeReads {r p M : ℕ} (P : Profile (r + 1)) (ω : MarkedInner) (j : ℕ) : Prop :=
  (IsFreeForward P p ω.width j → FreeNative P ω p M j) ∧
  (IsFreeForward P.rotate p ω.width j → FreeNative P.rotate ω.rotate p M j)

private def HeadCutsInBoth {m p w j : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  IsCut L (j * p) ∧ IsCut L (j * p + (w + 1)) ∧
    IsCut (antiT L) (j * p) ∧ IsCut (antiT L) (j * p + (w + 1))

private def StopRows {m p w j : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) : Prop :=
  NoLaterRows m w (j * p) L ∧ NoLaterRows m w (j * p) (antiT L) ∧
    (RowEq (pB m L (j * p) w) (pB m L 0 w) ∨
      RowEq (pB m (antiT L) (j * p) w) (pB m (antiT L) 0 w))

private theorem turn_windows_of_profile {r p : ℕ} (PH : Profile (r + 1)) {ω : MarkedInner}
    (hω : ω.IsLegal) (hwin : WindowsAgree p ω.E PH.cells) :
    WindowsAgree p ω.rotate.E PH.rotate.cells := by
  obtain ⟨v, hv⟩ := rotate_mate_cells PH (H := PH.cells) (v := 0) translate_zero.symm
  have h := windowsAgree_translate_right (Y := ω.rotate.E)
    (isConnectedSkew_rotate PH.isConnectedSkew_cells).2.1 (-v)
    (windowsAgree_rotate hω.1.1 PH.isConnectedSkew_cells hwin)
  rwa [hv, translate_translate_eq, neg_add_cancel, translate_zero] at h

set_option maxHeartbeats 1800000 in
-- This joins the chart's two transported boards at the target and at the two predecessor reads.
private theorem restore_internal_zero_head {r p M i k t r' : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells)
    (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n) (hS : PF.schur = PH.schur)
    (e : Prof.span PH = Prof.span PF) (hm : Prof.span PF = M * p + χ.ω.width)
    (hM : span χ.D = M)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : χ.ω.width = ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrialPrefixes PH ω p M t r' a D)
    (hgridP : GriddedBelow p (t * p + ω.width + 1) (ratioP PH (ω.compose (trialOuter r' M a D))))
    (hgridM : GriddedBelow p (t * p + ω.width + 1) (ratioM PH (ω.compose (trialOuter r' M a D))))
    (hi : 2 ≤ i) (hik : i < k) (hk : k < M)
    (hcuts : ∀ j, 1 ≤ j → j < M → IsDoublyFree PH p ω.width j →
      HeadCutsInBoth (j := j) (p := p) (w := ω.width) (Prof.properPaddedInverse PH))
    (hrun : ∀ j, i ≤ j → j < k → IsDoublyFree PH p ω.width j ∧ BothCornersZeroAt PH p ω.width j)
    (hpred : NativeInFreeReads (p := p) (M := M) PH ω (i - 1))
    (hCutP : IsFreeForward PH p ω.width (i - 1) →
      IsCut (Prof.properPaddedInverse PH) ((i - 1) * p) ∧
      IsCut (Prof.properPaddedInverse PH) ((i - 1) * p + (ω.width + 1)))
    (hCutM : IsFreeForward PH.rotate p ω.width (i - 1) →
      IsCut (antiT (Prof.properPaddedInverse PH)) ((i - 1) * p) ∧
      IsCut (antiT (Prof.properPaddedInverse PH)) ((i - 1) * p + (ω.width + 1)))
    (hstop : StopRows (p := p) (w := ω.width) (j := k) (castBoard PH e)) :
    NativeInFreeReads (p := p) (M := M) PH ω i := by
  let w := ω.width
  let m := Prof.span PF
  let L := castBoard PH e
  let W := bW m L
  have hm' : Prof.span PF = M * p + w := by simpa only [hwid] using hm
  have hspan : Prof.span PH = M * p + w := e.trans hm'
  obtain ⟨hsF, _, hM2, hp2, hwp⟩ := hχ.span_data hch
  have hp : 0 < p := by omega
  have hwP : w < p := by simpa only [hwid] using hwp
  have hiM : i < M := by omega
  have hi1 : 1 ≤ i := by omega
  have hiCut := hcuts i hi1 hiM (hrun i le_rfl hik).1
  have hwi : i * p + (w + 1) ≤ Prof.span PH + 1 := by
    have := Nat.mul_le_mul_right p hiM.le
    omega
  have hzP := (hrun i le_rfl hik).2.1
  have hzM := (hrun i le_rfl hik).2.2
  rw [corner_projOp_blk (properBoardPair PH).hL (properBoardPair PH).h0 hwi hiCut.1 hiCut.2.1] at hzP
  rw [corner_projOp_blk (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hwi
    hiCut.2.2.1 hiCut.2.2.2] at hzM
  obtain ⟨cs, s, b, R, C, hb, hI, hT, hBoth, x, hx, Z, CZ, IZ, hZ, hfZ, hzZ, _⟩ :=
    lem_native_pair_chart_exact_twoMark hχ hch PF PH hS 0 translate_zero.symm hω hper hwin hwid rfl
      rfl hi1 (by rwa [hM]) hw hiCut.1 hiCut.2.1 hiCut.2.2.1 hiCut.2.2.2 hzP hzM
  rw [hM] at hT
  have hf : (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s b R C 0 0 ∨
      (IZ.image Fin.val, CZ.image Fin.val) = slotHead cs s b R C 1 1 := by
    rcases hx with rfl | rfl
    · exact Or.inl hfZ
    · exact Or.inr hfZ
  let A := projOpOf Z jtSeries (unitU m L jtSeries)
  let B := adj (gram w W) A
  have hD := full_driver_agrees_of_trial_prefixes hχ.1 hχ.2 hch hS e hm hM ih hω hper hwid.symm
    hwin T (Or.inr ⟨hgridP, hgridM⟩) hb hI hT hBoth hZ hf
  obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  have hsF' : span PF.cells = (M' + 1) * p + w := by rw [hsF, hM, hM', hwid]
  obtain ⟨⟨hP0, hQ0⟩, _, _, _⟩ := chart_source_end_cuts_of_lt hS hχ.1 hch hχ.2 hwid hp2
    (by omega) hwP hsF'
  have hωr := MarkedInner.isLegal_rotate hω
  have hωrp := (MarkedInner.period_rotate ω).trans hper
  have hωrw := MarkedInner.width_rotate ω
  have hwinR := turn_windows_of_profile PH hω hwin
  have eR := (Domino.span_rotate_eq PH).trans e
  have hLR : antiT L = castBoard PH.rotate eR := antiT_castBoard_rotate PH e eR
  have hWR : bW m (antiT L) = W := by
    change bW m (antiT L) = bW m L
    unfold bW
    rw [Operators.antiT_antiT]
    ring
  have hsR : Prof.span PH.rotate = M * p + w := (Domino.span_rotate_eq PH).trans hspan
  have hKspanR : span ω.rotate.E = p + w := by
    have h : (span ω.rotate.E : ℤ) = ω.rotate.period + ω.rotate.width := hωr.1.span_eq
    rw [hωrp, hωrw] at h
    exact_mod_cast h
  obtain ⟨csR, sR, bR, RR, CR, hbR, hIR, hTR⟩ :=
    capIdentification_of_mark hωr hωrp hKspanR hp2 PH.rotate.isConnectedSkew_cells
      (Prof.span_cells.trans hsR) (by omega) hwinR
  have hCastP (x : ℕ) : IsCut (Prof.properPaddedInverse PH) x → IsCut L x :=
    (Compensation.isCut_cast e _ x).2
  have hCastM (x : ℕ) : IsCut (antiT (Prof.properPaddedInverse PH)) x → IsCut (antiT L) x := by
    intro h
    change IsCut (antiT (castBoard PH e)) x
    rw [castBoard, Strip.antiT_cast, Compensation.isCut_cast]
    exact h
  have hRun := head_eq_neutral_of_doubly_free_run hχ.1 hχ.2 hch hS e hm' hp2 hwP hwid hM hi1 hik hk
    hcuts hrun hb hI hT hZ hf hzZ hD hstop.1 hstop.2.1 hstop.2.2
  obtain ⟨hEqP, hEqM, _, _⟩ := hRun (by
    intro S hSA hSplit hzero hCapP hCapM h0 hTarget h1 _
    have hSB : S.B = B := congrArg (adj (gram w W)) hSA
    have hWeight : constantCoeff W ≠ 0 := castBoard_weight_nonzero PH e
    have hOpp : adj (gram w W) S.B = S.A := adj_adj (isUnit_det_gram hWeight) (gram_symm _) _
    refine entering_edge_of_selected_layout hχ hch hwid hM hS e hm' hω hper T.layout
      T.childData T.trial hi hiM (hrun i le_rfl hik).1 T.greatest hgridP hgridM
      S hZ hSA hSplit hzero hCapP hCapM h0 hTarget h1 (by rw [hSA, hSB]; exact hD) ?_ ?_
    · intro hfree
      obtain ⟨ca, cb⟩ := hCutP hfree
      exact ⟨hCastP _ ca, hCastP _ cb,
        native_projection_diff_of_freeNative PH e hω hper hp2 rfl hspan hwin hP0 hQ0 ca
          hb hI hT (hpred.1 hfree) S.A hCapP (by exact hCapM)⟩
    · intro hfree
      obtain ⟨ca, cb⟩ := hCutM hfree
      refine ⟨hCastM _ ca, hCastM _ cb, ?_⟩
      have hr0 := (isCut_rotate_iff PH _).2 hQ0
      have hr0' := (isCut_antiT_rotate PH _).2 hP0
      have hc := (isCut_rotate_iff PH _).2 ca
      have hcM : InitialCap (pB m (castBoard PH.rotate eR) 0 w) S.B := by rw [← hLR]; exact hCapM
      have hcP : InitialCap (pB m (antiT (castBoard PH.rotate eR)) 0 w)
          (adj (gram w (bW m (castBoard PH.rotate eR))) S.B) := by
        rw [← hLR, Operators.antiT_antiT, hWR, hOpp]; exact hCapP
      obtain ⟨c, hc'⟩ := native_projection_diff_of_freeNative PH.rotate eR hωr hωrp hp2 hωrw hsR
        hwinR hr0 hr0' hc hbR hIR hTR (hpred.2 hfree) S.B hcM hcP
      exact ⟨c, by rw [← hLR, hWR] at hc'; exact hc'⟩)
  have hZNative (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (hf : IsDoublyFree PH p w j)
      (he : pB m L (j * p) w = A) : FreeNative PH ω p M j := by
    have hj0 : 0 < j * p := Nat.mul_pos (by omega) hp
    have hjw : j * p + w < Prof.span PH := by
      have := Nat.mul_lt_mul_of_pos_right hjM hp
      omega
    obtain ⟨c1, c2, _, _⟩ := hcuts j hj hjM hf
    have prove (m' : ℕ) (e' : Prof.span PH = m') :
        let L' := castBoard PH e'
        pB m' L' (j * p) w = projOpOf Z jtSeries (unitU m' L' jtSeries) →
        headLists (wordX PH.cells) (wordY PH.cells) p w j = (IZ.image Fin.val, CZ.image Fin.val) := by
      subst m'
      exact headLists_eq_of_projOpOf_eq PH hj0 hjw c1 c2 hZ
    have hlist := prove m e he
    exact freeNative_of_headLists hω hper hp2 hspan hwin hj hjM
      (by simpa only [Nat.add_assoc] using c2) ⟨cs, s, b, R, C, hb, hI, hT, by rwa [hlist]⟩
  have hf := (hrun i le_rfl hik).1
  have hmir : IsDoublyFree PH p w (M - i) := by
    refine ⟨(isFreeForward_rotate_iff hspan hiM.le).1 hf.2, ?_⟩
    apply (isFreeForward_rotate_iff hspan (show M - i ≤ M by omega)).2
    simpa only [show M - (M - i) = i by omega] using hf.1
  obtain ⟨cm1, cm2, cm3, cm4⟩ := hcuts (M - i) (by omega) (by omega) hmir
  obtain ⟨_, _, ci3, ci4⟩ := hiCut
  have hmirror : i * p + (w + 1) + (M - i) * p = m + 1 := by
    change _ = Prof.span PF + 1
    have h := congrArg (fun x => x * p) (show i + (M - i) = M by omega)
    rw [Nat.add_mul] at h
    omega
  obtain ⟨_, _, _, hL, hL0, hLlast, _, _⟩ := castBoardPair PH e
  obtain ⟨hLm, hLm0, _⟩ := board_antiT hL hL0 hLlast
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 hL0)]; exact one_ne_zero
  have hUm : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hLm.row_eq_zero 0 hLm0)]; exact one_ne_zero
  have hrefl : pB m L ((M - i) * p) w = adj (gram w W) (pB m (antiT L) (i * p) w) :=
    blk_projOp_adj_antiT hmirror (hCastP _ cm1) (hCastP _ cm2) (hCastM _ cm3)
      (hCastM _ cm4) (hCastM _ ci3) (hCastM _ ci4) hU hUm
  rw [hEqM] at hrefl
  have hrefl' : pB m L ((M - i) * p) w = A := hrefl.trans
    (adj_adj (isUnit_det_gram (castBoard_weight_nonzero PH e)) (gram_symm _) _)
  have hmNative := hZNative (M - i) (by omega) (by omega) hmir hrefl'
  have hmTurn := freeNative_rotate PH hω hper hp hspan cm1 hmNative
  rw [show M - (M - i) = i by omega] at hmTurn
  exact ⟨fun _ => hZNative i hi1 hiM hf hEqP, fun _ => hmTurn⟩

set_option maxHeartbeats 1800000 in
-- The least unreturned head uses both physical readings of the same selected layout.
private theorem all_native_of_gridded_trial {r p t r' : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ n < PF.cells.card, Ribbon.ThmPitchAt n) (hS : PF.schur = PH.schur)
    (e : Prof.span PH = Prof.span PF) {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p)
    (hwid : χ.ω.width = ω.width) (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrialPrefixes PH ω p (span χ.D) t r' a D)
    (hgP : GriddedBelow p (t * p + ω.width + 1)
      (ratioP PH (ω.compose (trialOuter r' (span χ.D) a D))))
    (hgM : GriddedBelow p (t * p + ω.width + 1)
      (ratioM PH (ω.compose (trialOuter r' (span χ.D) a D)))) :
    ∀ j, 1 ≤ j → j < span χ.D → NativeInFreeReads (p := p) (M := span χ.D) PH ω j := by
  classical
  let M := span χ.D
  let w := ω.width
  let m := Prof.span PF
  let L := castBoard PH e
  obtain ⟨hsF, _, hM2, hp2, hwp⟩ := hχ.span_data hch
  have hp : 0 < p := by omega
  have hwP : w < p := by simpa only [hwid] using hwp
  have hm : Prof.span PF = M * p + χ.ω.width := Prof.span_cells.symm.trans hsF
  have hsPH : Prof.span PH = M * p + w := e.trans (by simpa only [hwid] using hm)
  have hsch : cellSchur PH.cells = cellSchur PF.cells := by simpa only [cellSchur_cells] using hS.symm
  have hv : PH.cells = translate 0 PH.cells := translate_zero.symm
  have hKspan : span ω.E = p + χ.ω.width := by
    have h : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hper, ← hwid] at h
    exact_mod_cast h
  have cutsP (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (hf : IsFreeForward PH p w j) :
      IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) := by
    have h := freeHeadCuts_of_chart_mate ih hχ hch rfl hD PH.isConnectedSkew_cells hsch PH hv
      hω hper hKspan hwin hj hjM (by simpa only [hwid] using hf)
    simpa only [hwid] using h
  have cutsM (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (hf : IsFreeForward PH.rotate p w j) :
      IsCut (antiT (Prof.properPaddedInverse PH)) (j * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (w + 1)) := by
    have hf' := (isFreeForward_rotate_iff hsPH hjM.le).1 hf
    obtain ⟨c1, c2⟩ := cutsP (M - j) (by omega) (by omega) hf'
    have h : j * p + (M - j) * p = M * p := by
      rw [← Nat.add_mul, show j + (M - j) = M by omega]
    constructor
    · apply Ribbon.isCut_antiT_of _ (by omega)
      rwa [show Prof.span PH + 1 - j * p = (M - j) * p + (w + 1) by omega]
    · apply Ribbon.isCut_antiT_of _ (by omega)
      rwa [show Prof.span PH + 1 - (j * p + (w + 1)) = (M - j) * p by omega]
  have cuts (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (hf : IsDoublyFree PH p w j) :
      HeadCutsInBoth (j := j) (p := p) (w := w) (Prof.properPaddedInverse PH) :=
    ⟨(cutsP j hj hjM hf.1).1, (cutsP j hj hjM hf.1).2,
      (cutsM j hj hjM hf.2).1, (cutsM j hj hjM hf.2).2⟩
  have hlow : p + w + 1 ≤ t * p + w + 1 := by
    have hh := Nat.mul_le_mul_right p T.t_pos
    rw [one_mul] at hh
    omega
  obtain ⟨hdP, hdM⟩ := first_headDev_pair_of_gridded_trial PH T.trial hp hwP (by omega) hsPH
    (hgP.mono hlow) (hgM.mono hlow)
  have hdP' : Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width 1 = 0 := by
    rw [hwid]; exact hdP
  have hdM' : Cell.headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width 1 = 0 := by
    rw [hwid]; exact hdM
  obtain ⟨hFirstP, hFirstM, hLastP⟩ :=
    boundary_native_of_first_rows hχ hch hD ih hS hω hper hwid hwin hdP' hdM'
  have hFirst : NativeInFreeReads (p := p) (M := M) PH ω 1 := by
    constructor
    · intro h; exact hFirstP (by simpa only [hwid] using h)
    · intro h; exact hFirstM (by simpa only [hwid] using h)
  have hLast : NativeInFreeReads (p := p) (M := M) PH ω (M - 1) := by
    constructor
    · intro h
      exact hLastP (by simpa only [hwid] using h)
    · intro hf
      have hf0 := (isFreeForward_rotate_iff hsPH (show M - 1 ≤ M by omega)).1 hf
      have hf1 : IsFreeForward PH p w 1 := by
        simpa only [show M - (M - 1) = 1 by omega] using hf0
      exact freeNative_rotate PH hω hper hp hsPH (cutsP 1 le_rfl (by omega) hf1).1 (hFirst.1 hf1)
  have hsR : Prof.span PH.rotate = M * p + w := (Domino.span_rotate_eq PH).trans hsPH
  have hlen (l : ℕ) (hl : l ≤ t) : l * p + w + 1 ≤ t * p + w + 1 := by
    have := Nat.mul_le_mul_right p hl
    omega
  have hbare (j : ℕ) (hj : 1 ≤ j) (hjM : j < M) (hf : IsDoublyFree PH p w j)
      (hn : ¬ BothCornersZeroAt PH p w j) :
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 ∨
      blk (antiT (Prof.properPaddedInverse PH)) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 := by
    by_contra! h
    have hjw : j * p + (w + 1) ≤ Prof.span PH + 1 := by
      have := Nat.mul_le_mul_right p hjM.le
      omega
    obtain ⟨c1, c2, c3, c4⟩ := cuts j hj hjM hf
    apply hn
    refine ⟨?_, ?_⟩
    · rw [corner_projOp_blk (properBoardPair PH).hL (properBoardPair PH).h0 hjw c1 c2]
      exact h.1
    · rw [corner_projOp_blk (properBoardPair PH).turn.hL (properBoardPair PH).turn.h0 hjw c3 c4]
      exact h.2
  have cast_stop (m' : ℕ) (e' : Prof.span PH = m') (j : ℕ)
      (h : StopRows (p := p) (w := w) (j := j) (Prof.properPaddedInverse PH)) :
      StopRows (p := p) (w := w) (j := j) (castBoard PH e') := by
    subst m'
    exact h
  have stop_at (k : ℕ) (hk : 1 ≤ k) (hkM : k < M)
      (hpPrev : IsDoublyFree PH p w (k - 1))
      (hstop : ¬ (IsDoublyFree PH p w k ∧ BothCornersZeroAt PH p w k ∧ k ≠ M - 1)) :
      StopRows (p := p) (w := w) (j := k) L := by
    by_cases hf : IsDoublyFree PH p w k
    · obtain ⟨cp, cp', cm, cm'⟩ := cuts k hk hkM hf
      by_cases hz : BothCornersZeroAt PH p w k
      · have he : k = M - 1 := Classical.not_not.mp (fun h => hstop ⟨hf, hz, h⟩)
        have hn : NativeInFreeReads (p := p) (M := M) PH ω k := he.symm ▸ hLast
        have hspanK : span ω.E = p + w := by simpa only [hwid] using hKspan
        obtain ⟨cs, s, t', R, C, hb, hI, hT⟩ := capIdentification_of_mark hω hper hspanK
          hp2 PH.isConnectedSkew_cells (Prof.span_cells.trans hsPH) (by omega) hwin
        obtain ⟨M', hM'⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
        have hsF' : span PF.cells = (M' + 1) * p + w := by
          rw [hsF, ← hM', hwid]
        obtain ⟨⟨h0, _⟩, _, _, _⟩ := chart_source_end_cuts_of_lt hS hχ.1 hch hχ.2 hwid hp2
          (by omega) hwP hsF'
        obtain ⟨hn1, hn2⟩ :=
          native_stop_rows_of_freeNative PH hω hper hp2 hsPH hwin h0 cp hb hI hT (hn.1 hf.1)
        exact cast_stop m e k ⟨hn1, noLaterRows_of_cut cm', Or.inl hn2⟩
      · have hjw : k * p + (w + 1) ≤ Prof.span PH + 1 := by
          have := Nat.mul_le_mul_right p hkM.le
          omega
        have h := spanning_stop_rows_of_chart hχ hch hS hω hper hwid.symm hwin
          (by simpa only [hwid] using hw) hk hkM (by simpa only [hwid] using hjw)
          cp (by simpa only [hwid] using cp') cm (by simpa only [hwid] using cm')
          (by simpa only [hwid] using hz)
        let P := Prof.properPaddedInverse PH
        change NoLaterRows (Prof.span PH) χ.ω.width (k * p) P ∧
          NoLaterRows (Prof.span PH) χ.ω.width (k * p) (antiT P) ∧
          (RowEq (pB (Prof.span PH) P (k * p) χ.ω.width) (pB (Prof.span PH) P 0 χ.ω.width) ∨
            RowEq (pB (Prof.span PH) (antiT P) (k * p) χ.ω.width)
              (pB (Prof.span PH) (antiT P) 0 χ.ω.width)) at h
        rw [hwid] at h
        exact cast_stop m e k h
    · have hprefix : p ≤ t * p + w + 1 := by omega
      exact covered_stop_pair_rows_of_selected_trial PH e hsPH hp hwP hk hkM hpPrev hf
        T.trial (hgP.mono hprefix) (hgM.mono hprefix) (fun h => (cutsP k hk hkM h).2)
        (fun h => (cutsM k hk hkM h).2)
  intro i
  induction i using Nat.strong_induction_on with
  | _ i earlier =>
    intro hi hiM
    by_cases h1 : i = 1
    · simpa only [h1] using hFirst
    by_cases hlast : i = M - 1
    · simpa only [hlast] using hLast
    by_cases hP : IsFreeForward PH p w i
    · by_cases hT : IsFreeForward PH.rotate p w i
      · have hf : IsDoublyFree PH p w i := ⟨hP, hT⟩
        by_cases hz : BothCornersZeroAt PH p w i
        · let Q : ℕ → Prop := fun j => IsDoublyFree PH p w j ∧ BothCornersZeroAt PH p w j ∧ j ≠ M - 1
          have hLast' : ¬ Q (M - 1) := fun h => h.2.2 rfl
          obtain ⟨k, hik, hkLast, hk, hrun⟩ :=
            exists_first_run_stop (Q := Q) (i := i) ⟨hf, hz, hlast⟩ (by omega : i ≤ M - 1) hLast'
          have hi2 : 2 ≤ i := by omega
          have hpPrev := earlier (i - 1) (by omega) (by omega) (by omega)
          have hstop := stop_at k (by omega) (by omega) (hrun (k - 1) (by omega) (by omega)).1 hk
          exact restore_internal_zero_head hχ hch ih hS e hm rfl hω hper hwid hwin hw
            T hgP hgM hi2 hik (by omega) cuts (fun j hj hjk => ⟨(hrun j hj hjk).1, (hrun j hj hjk).2.1⟩)
            hpPrev (cutsP (i - 1) (by omega) (by omega)) (cutsM (i - 1) (by omega) (by omega)) hstop
        · obtain ⟨cP, cP', cT, cT'⟩ := cuts i hi hiM hf
          obtain ⟨hnP, hnT, _⟩ := freeNative_pair_spanning_of_chart_twoMark hχ hch hS hω hper
            hwin hwid hw hi hiM cP cP' cT cT' (hbare i hi hiM hf hz)
          exact ⟨fun _ => hnP, fun _ => hnT⟩
      · obtain ⟨b, l, hL, hb, hbl⟩ : ∃ b l, LargeComp PH.rotate p w b l ∧ b ≤ i ∧ i ≤ b + l :=
          Classical.not_not.mp hT
        have hbound := hlen l (T.greatest _ _ (Strip.largeComp_rotate hsPH hL).2)
        exact ⟨fun _ => (singly_free_native_of_selected_trial hχ hch hS hD ih hω hper hwid hwin
            rfl T.trial hi hiM hP hL hb hbl (hgP.mono hbound) (hgM.mono hbound)).1,
          fun h => (hT h).elim⟩
    · by_cases hT : IsFreeForward PH.rotate p w i
      · obtain ⟨b, l, hL, hb, hbl⟩ : ∃ b l, LargeComp PH p w b l ∧ b ≤ i ∧ i ≤ b + l :=
          Classical.not_not.mp hP
        have hbound := hlen l (T.greatest _ _ hL)
        exact ⟨fun h => (hP h).elim,
          fun _ => (singly_free_turned_native_of_selected_trial hχ hch hS hD ih hω hper hwid hwin
            rfl T.trial hi hiM hT hL hb hbl (hgP.mono hbound) (hgM.mono hbound)).1⟩
      · exact ⟨fun h => (hP h).elim, fun h => (hT h).elim⟩

/-- Every free forward head of a positive-width mate is native to the supplied mark whose end
windows agree with the mate. Chart reconstruction is used only at smaller parent areas. -/
theorem freeNative_of_marked_windows {r p : ℕ} {PF PH : Profile (r + 1)} {χ : Chart}
    (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf PF.cells) (hD : ¬ IsRibbon χ.D)
    (ih : ∀ m < PF.cells.card, Ribbon.ThmPitchAt m) (hS : PF.schur = PH.schur)
    {ω : MarkedInner} (hω : ω.IsLegal) (hper : ω.period = p) (hwid : χ.ω.width = ω.width)
    (hwin : WindowsAgree p ω.E PH.cells) (hw : 0 < ω.width) {j : ℕ} (hj1 : 1 ≤ j)
    (hjM : j < span χ.D) (hf : IsFreeForward PH p ω.width j) :
    FreeNative PH ω p (span χ.D) j := by
  have hchart := hch
  obtain ⟨u, hu⟩ := hchart
  obtain ⟨A, B, h0, _, _, _, _, hl⟩ := chart_mate_posComp_of_not_ribbon hχ hu hS hD
  obtain ⟨t, r', a, D, T⟩ :=
    selectedTrialPrefixes_of_chart hS hχ.1 hch hχ.2 rfl ih hω hper hwid hwin ⟨A, B, h0, hl⟩
  have e := span_eq_of_schur_eq' PH PF hS.symm
  obtain ⟨hgP, hgM⟩ :=
    gridded_through_greatest_of_selected_trial hχ hch hD ih hS e hω hper hwid hwin hw T
  exact (all_native_of_gridded_trial hχ hch hD ih hS e hω hper hwid hwin hw T hgP hgM
    j hj1 hjM).1 hf

set_option maxHeartbeats 1200000 in
-- Select one trial, settle its greatest head, then read the literal flags of each native head.
theorem freeHeadIsNative_twoMark : FreeHeadIsNative := by
  intro n ih F χ p hχ hF hn hD H hH hS j hj1 hjM hf r PH v hHv
  rcases Nat.eq_zero_or_pos χ.ω.width with hw0 | hw
  · exact neutral_lists_of_chart_width_zero ih hχ hF hn hD hw0 hH hS PH hHv hj1 hjM hf
  obtain ⟨q, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hs : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hq : q + 1 = r + 1 := profile_index_eq PF PH hs
  obtain rfl : q = r := by omega
  have hch := Cell.isChartOf_cells hF PF u hu
  have hcard : PF.cells.card = n := by rw [← hn, hu, card_translate]
  obtain ⟨ω, hω, hper, hwω, hKspan, hwin⟩ :=
    exists_mark_of_induction n ih F χ p hχ hF hn hD H hH hS
  have hwinP : WindowsAgree p ω.E PH.cells := by
    have h := windowsAgree_translate_right (Y := ω.E) hH.2.1 (-v) hwin
    rwa [hHv, translate_translate_eq, neg_add_cancel, translate_zero] at h
  have hfree : IsFreeForward PH p ω.width j := by
    rw [hwω]
    exact (isFreeForward_iff_no_largeMateComp PH hHv p χ.ω.width j).mpr hf
  have hN := freeNative_of_marked_windows hχ hch hD (hcard ▸ ih) hs hω hper hwω.symm hwinP
    (hwω.symm ▸ hw) hj1 hjM hfree
  have hsp := span_mate_of_chart hχ hF hD hS PH v hHv
  have hsp' : Prof.span PH = span χ.D * p + ω.width := by rwa [hwω]
  obtain ⟨_, _, hM, hp, _⟩ := hχ.span_data hF
  obtain ⟨cs, s, b, R, C, hb, hI, hT⟩ := capIdentification_of_mark hω hper
    (by rwa [hwω]) hp PH.isConnectedSkew_cells (Prof.span_cells.trans hsp') (by omega) hwinP
  have hn := neutral_lists_of_freeNative PH hω hper hp hsp' hwinP hb hI hT hN
  rw [hwω] at hI hT hn
  exact ⟨cs, s, b, R, C, hb, hI, hT, hn⟩

end SkewRestorationClock.Grid
