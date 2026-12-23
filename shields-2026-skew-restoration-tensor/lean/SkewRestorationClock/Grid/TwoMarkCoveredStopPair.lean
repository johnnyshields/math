/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkCoveredStopPair.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.TwoMarkCoveredStopRows
import SkewRestorationClock.Grid.TwoMarkCalibratedTrial

/-! The first covered receiver has the two later-row bounds and a native positive row
comparison, using the same selected trial in both readings. -/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Cell
  SkewRestorationClock.Compensation SkewRestorationClock.Domino
  SkewRestorationClock.Strip SkewRestorationClock.Probes PowerSeries Matrix

/-- If a covered receiver follows a doubly free sender, every covering component starts
at the receiver. Transfer the trial rows in the covered reads and use the head cut in any
free read. -/
theorem covered_stop_pair_rows_of_private_return {r m p w j : ℕ} (PH : Profile (r + 1))
    (hj : 0 < j) (hpred : IsDoublyFree PH p w (j - 1))
    (hstop : ¬ IsDoublyFree PH p w j)
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {RP RM : LambdaField⟦X⟧}
    (hretP : PrivateReturn jtSeries (unitU m LH jtSeries) (unitU m LT jtSeries)
      (unitU m (antiT LH) jtSeries) (unitU m (antiT LT) jtSeries) RP RM
      LH LT p w (LargeComp PH p w))
    (hretM : PrivateReturn jtSeries (unitU m (antiT LH) jtSeries) (unitU m (antiT LT) jtSeries)
      (unitU m LH jtSeries) (unitU m LT jtSeries) RM RP
      (antiT LH) (antiT LT) p w (LargeComp PH.rotate p w))
    (hgP : AgreeBelow (w + 1) RP 1) (hgM : AgreeBelow (w + 1) RM 1)
    (hfreeP : IsFreeForward PH p w j → IsCut LH (j * p + (w + 1)))
    (hfreeM : IsFreeForward PH.rotate p w j → IsCut (antiT LH) (j * p + (w + 1)))
    (hendP : ∀ l, LargeComp PH p w j l → j * p + (l * p + w + 1) ≤ m + 1 ∧
      IsCut LH (j * p + (l * p + w + 1)))
    (hendM : ∀ l, LargeComp PH.rotate p w j l → j * p + (l * p + w + 1) ≤ m + 1 ∧
      IsCut (antiT LH) (j * p + (l * p + w + 1)))
    (htP : NoLaterRows m w (j * p) LT) (htM : NoLaterRows m w (j * p) (antiT LT))
    (hdevP : Cell.headDev LT p w j = 0) (hdevM : Cell.headDev (antiT LT) p w j = 0)
    (hiP : RowEq (pB m LT 0 w) (pB m LH 0 w))
    (hiM : RowEq (pB m (antiT LT) 0 w) (pB m (antiT LH) 0 w)) :
    NoLaterRows m w (j * p) LH ∧ NoLaterRows m w (j * p) (antiT LH) ∧
    (RowEq (pB m LH (j * p) w) (pB m LH 0 w) ∨
      RowEq (pB m (antiT LH) (j * p) w) (pB m (antiT LH) 0 w)) := by
  classical
  have hstart {P : Profile (r + 1)} (hf : IsFreeForward P p w (j - 1))
      (hc : ¬ IsFreeForward P p w j) : ∃ l, LargeComp P p w j l := by
    obtain ⟨b, l, hL, hb, hbl⟩ : ∃ b l, LargeComp P p w b l ∧ b ≤ j ∧ j ≤ b + l :=
      Classical.not_not.mp hc
    have e := largeComp_start_of_free_pred hj hf hL hb hbl
    exact ⟨l, e ▸ hL⟩
  have hcovP (hc : ¬ IsFreeForward PH p w j) :
      NoLaterRows m w (j * p) LH ∧ RowEq (pB m LH (j * p) w) (pB m LH 0 w) := by
    obtain ⟨l, hL⟩ := hstart hpred.1 hc
    exact covered_stop_rows_of_private_return hretP hL (hendP l hL).1 (hendP l hL).2
      hgP htP hdevP hiP
  have hcovM (hc : ¬ IsFreeForward PH.rotate p w j) :
      NoLaterRows m w (j * p) (antiT LH) ∧
        RowEq (pB m (antiT LH) (j * p) w) (pB m (antiT LH) 0 w) := by
    obtain ⟨l, hL⟩ := hstart hpred.2 hc
    exact covered_stop_rows_of_private_return hretM hL (hendM l hL).1 (hendM l hL).2
      hgM htM hdevM hiM
  by_cases hP : IsFreeForward PH p w j
  · have hM := hcovM (fun h => hstop ⟨hP, h⟩)
    exact ⟨noLaterRows_of_cut (hfreeP hP), hM.1, Or.inr hM.2⟩
  · obtain ⟨hrows, hroweq⟩ := hcovP hP
    refine ⟨hrows, ?_, Or.inl hroweq⟩
    by_cases hM : IsFreeForward PH.rotate p w j
    · exact noLaterRows_of_cut (hfreeM hM)
    · exact (hcovM hM).1

set_option maxHeartbeats 800000 in
-- Elaborates both return formulas on the same dependent trial-board index.
/-- The covered-stop row triple from the literal two-mark calibration trial. The low-grid
comparison through `p - 1` is sufficient, so this applies before greatest-head settlement. -/
theorem covered_stop_pair_rows_of_selected_trial {r m p M j r' : ℕ} (PH : Profile (r + 1))
    (hspan : Prof.span PH = m) {ω : MarkedInner} (hsp : Prof.span PH = M * p + ω.width)
    (hp : 0 < p) (hwp : ω.width < p) (hj : 0 < j) (hjM : j < M)
    (hpred : IsDoublyFree PH p ω.width (j - 1)) (hstop : ¬ IsDoublyFree PH p ω.width j)
    {a : ℕ → ℕ} {D : ℕ → Diagram} (T : SelectedTrial PH ω p M r' a D)
    (hgP : GriddedBelow p p (ratioP PH (ω.compose (trialOuter r' M a D))))
    (hgM : GriddedBelow p p (ratioM PH (ω.compose (trialOuter r' M a D))))
    (hfreeP : IsFreeForward PH p ω.width j →
      IsCut (Prof.properPaddedInverse PH) (j * p + (ω.width + 1)))
    (hfreeM : IsFreeForward PH.rotate p ω.width j →
      IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (ω.width + 1))) :
    let L := castBoard PH hspan
    NoLaterRows m ω.width (j * p) L ∧ NoLaterRows m ω.width (j * p) (antiT L) ∧
    (RowEq (pB m L (j * p) ω.width) (pB m L 0 ω.width) ∨
      RowEq (pB m (antiT L) (j * p) ω.width) (pB m (antiT L) 0 ω.width)) := by
  subst m
  have hlow {R : LambdaField⟦X⟧} (h0 : constantCoeff R = 1) (hg : GriddedBelow p p R) :
      AgreeBelow (ω.width + 1) R 1 := by
    intro x hx
    rcases Nat.eq_zero_or_pos x with rfl | hx0
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h0, constantCoeff_one]
    · rw [hg x (by omega) (fun hd => by have := Nat.le_of_dvd hx0 hd; omega),
        coeff_one, if_neg hx0.ne']
  have hP := hlow (ratio_p_const PH) hgP
  have hM := hlow (ratio_m_const PH (ω.compose (trialOuter r' M a D))) hgM
  have hbound {P : Profile (r + 1)} (hsP : Prof.span P = M * p + ω.width)
      {l : ℕ} (hL : LargeComp P p ω.width j l) :
      j * p + (l * p + ω.width + 1) ≤ Prof.span PH + 1 := by
    have hle := Nat.mul_le_mul_right p (largeComp_end_lt hp hsP hL).le
    rw [Nat.add_mul] at hle
    omega
  have hsR : Prof.span PH.rotate = M * p + ω.width := (Domino.span_rotate_eq PH).trans hsp
  obtain ⟨htP, htM⟩ := T.noLater j hjM
  obtain ⟨hdP, hdM⟩ := T.headDev j hj hjM
  have hretM := T.returnM
  rw [Operators.antiT_antiT (Prof.properPaddedInverse PH), Operators.antiT_antiT T.board] at hretM
  refine covered_stop_pair_rows_of_private_return PH hj hpred hstop T.returnP hretM
    hP hM hfreeP hfreeM ?_ ?_ htP htM hdP hdM ?_ ?_
  · intro l hl
    exact ⟨hbound hsp hl, (hcutH_of_largeComp PH p ω.width j l hl).2⟩
  · intro l hl
    exact ⟨hbound hsR hl, (isCut_rotate_iff PH _).1 (hcutH_of_largeComp PH.rotate p ω.width j l hl).2⟩
  · intro i _ k
    exact congrFun (congrFun T.initialP.symm i) k
  · intro i _ k
    exact congrFun (congrFun T.initialM.symm i) k

end SkewRestorationClock.Grid
