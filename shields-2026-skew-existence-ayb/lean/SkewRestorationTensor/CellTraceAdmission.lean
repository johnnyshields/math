/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellTraceAdmission.lean (cited tensor)
import SkewRestorationTensor.CellAdmissionExit
import SkewRestorationTensor.CellRunEdges
import SkewRestorationTensor.CellRunRegister
import SkewRestorationTensor.FieldReality

/-!
# Direct admission at two free first heads

The first stop of `lem:cell` is either an earlier spanning head or the earliest cell start.
Before the stop the four actual readings supply the paired self and outgoing observations.
The closed path then gives the projected cap comparison, which constructs the mark on the cell.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Cell SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip SkewRestorationClock.Windows
  SkewRestorationClock.Domino PowerSeries Matrix
open ClosedPath (Block Coeff HasScalarImage edge edgeError adjoint adjoint_adjoint rho)
open ExceptionalHeadObservations (HeadCuts reflect_zero_corners)

set_option maxHeartbeats 2500000 in
-- The four cut boards, their opposite caps, and the finite run share dependent dimensions.
/-- The two-free-first branch of `lem:cell`, with the pointwise observations produced from the
actual chart, mate, and common cell. -/
theorem cell_mark_of_two_free_firsts {r s p : ℕ} {P Q : Profile (r + 1)} (K : Profile s)
    {χ : Chart} (hχ : IsProperLegalOfPitch χ p) (hch : χ.IsChartOf P.cells)
    (hS : P.schur = Q.schur) (hwpos : 0 < χ.ω.width)
    (hK : Prof.span K = p + χ.ω.width) (hwin : WindowsAgree p K.cells Q.cells)
    (hKS : K.schur = cellSchur χ.ω.E) (hcells : AllLargeAreCells Q p χ.ω.width)
    (hlarge : ∃ a l, LargeComp Q p χ.ω.width a l)
    (hfree : ¬ ((∃ l, LargeComp Q p χ.ω.width 1 l) ∨
      ∃ a l, LargeComp Q p χ.ω.width a l ∧ a + l = span χ.D - 1)) :
    LegalMarkOn p χ.ω.width K.cells := by
  classical
  let : IsFormallyReal LambdaField := complete_letter_field_formally_real
  have e : Prof.span Q = Prof.span P := span_eq_of_schur_eq' Q P hS.symm
  let m := Prof.span P
  let M := span χ.D
  let w := χ.ω.width
  let L := castBoard Q e
  let F := Prof.properPaddedInverse P
  let W := bW m L
  let wt := rhoRow w W
  let A := pB m L 0 w
  let B₁ := pB m L p w
  let T := pB m L (M * p) w
  let Tm := pB m (antiT L) (M * p) w
  obtain ⟨hsp, _, hM, hp, hwp⟩ := hχ.span_data hch
  have hm : m = M * p + w := Prof.span_cells.symm.trans hsp
  obtain ⟨O⟩ := cell_observed_stop K hχ hch hS e hwpos hK hwin hcells hlarge hfree
  have hfc : FreeHeadCuts L p w M (CoverHead Q p w) := by
    have h := O.free_cuts
    rwa [O.mate] at h
  have c0 : IsCut L (w + 1) := by
    have h := O.first.cH0
    rwa [O.mate] at h
  have cM : IsCut L (M * p) := by
    have h := O.terminal_cut
    rwa [O.mate] at h
  have c0Q := (Compensation.isCut_cast e _ _).mp c0
  have cMQ := (Compensation.isCut_cast e _ _).mp cM
  have hW : boardW m L jtSeries = W := by simp only [boardW, wOf, W, mul_assoc]
  have hplus : ∀ u, rho wt u = 0 → B₁ *ᵥ u = T *ᵥ u := by
    have h := O.free_first_plus
    rw [O.mate, hW] at h
    exact h
  have hminus : ∀ u, rho wt u = 0 → pB m (antiT L) p w *ᵥ u = Tm *ᵥ u := by
    have h := O.free_first_minus
    rw [O.mate, hW] at h
    exact h
  have finish (hproj : ∀ u, rho wt u = 0 → ∃ a : LambdaField,
      (A - T) *ᵥ u = a • (Pi.single 0 1 : Coeff LambdaField w)) : LegalMarkOn p w K.cells := by
    apply cell_mark_of_mate_projected_admission Q K hχ.1.2.2.2 hχ.2 hp (by
      have := Nat.mul_le_mul_right p (show 1 ≤ M by omega)
      simpa only [one_mul] using this) hKS (e.trans hm).symm hwin c0Q cMQ
    dsimp only
    intro u hu
    have hWQ := hW.symm.trans (boardW_castBoard Q e)
    have hu' : rho wt u = 0 := by
      change rho (headCoefficientWeight W w) u = 0
      rw [hWQ]
      exact hu
    have h := hproj u hu'
    simpa only [A, T, pB, headA, headT, L, Cell.blk_projOp_cast] using h
  by_cases hk : O.index = 1
  · apply finish
    have hr := O.stop_plus
    rw [hk, one_mul, O.mate] at hr
    have hB : HasScalarImage (A - B₁) := (ClosedPath.hasScalarImage_iff _).2 (fun i j hi =>
      sub_eq_zero.mpr (hr i (fun e => hi (Fin.ext e)) j).symm)
    intro u hu
    obtain ⟨a, ha⟩ := hB u
    rw [Matrix.sub_mulVec, hplus u hu] at ha
    exact ⟨a, by rwa [Matrix.sub_mulVec]⟩
  let k := O.index
  have hk2 : 2 ≤ k := by have := O.positive; change O.index ≠ 1 at hk; omega
  have hkM : k < M := O.internal
  have hsrc (i : ℕ) (hi : 1 ≤ i) (hiK : i < k) :
      pB m F (i * p) w = pB m F ((M - 1) * p) w ∧
      pB m (antiT F) (i * p) w = pB m (antiT F) ((M - 1) * p) w := by
    have ED := freeEnterData_of_chart hS hχ.1 hch hχ.2 rfl rfl e hfc (e.trans hm)
    have h := cell_run_stationary_register hχ hch hS e hwpos hk2 hkM ED O.before O.zero_corners
      hi hiK
    exact ⟨h.1.1.trans h.2.1.1.symm, h.1.2.trans h.2.1.2.symm⟩
  have hP : NoLaterRows m w (k * p) L := by have h := O.row_mate_plus; rwa [O.mate] at h
  have hN : NoLaterRows m w (k * p) (antiT L) := by have h := O.row_mate_minus; rwa [O.mate] at h
  have hstop : InitialCap A (pB m L (k * p) w) := by
    intro i j hi
    have h := O.stop_plus i (fun e => hi (Fin.ext e)) j
    rwa [O.mate] at h
  obtain ⟨refP, refM⟩ := CellRunEdges.reference_caps_of_free_first hχ hch hS rfl rfl hfc
    (O.before 1 le_rfl (by omega)) (fun u hu => hplus u (by rw [hW] at hu; exact hu))
    (fun u hu => hminus u (by rw [hW] at hu; exact hu))
  obtain ⟨hpaired, hinside, hexit, hself⟩ := CellRunEdges.observations_of_stationary_source
    hχ hch hS rfl rfl hfc hk2 hkM O.before hsrc refP refM hP hN (Or.inl hstop)
  let Cp := pB m L ((M - 1) * p) w
  let Cm := pB m (antiT L) ((M - 1) * p) w
  let Xn (i : ℕ) := pB m L (i * p) w - Cp
  let n := k - 2
  have hkN : k = n + 2 := by dsimp [n]; omega
  let X (i : Fin (n + 3)) : Block LambdaField w :=
    if 1 ≤ i.val ∧ i.val < k then Xn i.val else 0
  have hx : ∀ i, i ≠ 0 → i ≠ Fin.last (n + 2) → X i = Xn i.val := by
    intro i hi hj
    have h1 : 1 ≤ i.val := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
    have h2 : i.val < k := by
      by_contra! h
      exact hj (Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega))
    simp only [X, h1, h2, and_self, ite_true]
  have hx1 : X (Fin.succ 0) = Xn 1 :=
    hx _ (by simp) (by intro h; have := congrArg Fin.val h; simp at this)
  obtain ⟨hin, hout⟩ := CellRunEdges.observations_fin Xn X hx (hkN ▸ hinside) (by
    have he : k - 1 = n + 1 := by omega
    rwa [he] at hexit)
  have hED := freeEnterData_of_chart hS hχ.1 hch hχ.2 rfl rfl e hfc (e.trans hm)
  have hfr := O.before 1 le_rfl (by omega)
  obtain ⟨_, cQ1⟩ := cell_head_cuts_of_free_data hED le_rfl (by omega) hfr.1 hfr.2
  obtain ⟨_, cQR⟩ := cell_head_cuts_of_free_data hED (by omega : 1 ≤ M - 1) (by omega)
    hfr.2 (by rw [show M - (M - 1) = 1 by omega]; exact hfr.1)
  have hzR := reflect_zero_corners (e.trans hm) (by omega : 1 ≤ M) cQ1 cQR
    (O.zero_corners 1 le_rfl (by omega))
  have cornerCast (i : ℕ) (h : BothCornersZeroAt Q p w i) :
      pB m L (i * p) w 0 (Fin.last w) = 0 := by
    simpa only [pB, L, Cell.blk_projOp_cast] using h.1
  have hxcorner (i : Fin (n + 3)) : X i 0 (Fin.last w) = 0 := by
    by_cases hi : 1 ≤ i.val ∧ i.val < k
    · have hXi : X i = Xn i.val := ite_eq_left hi
      rw [hXi]
      change (pB m L (i.val * p) w - Cp) 0 (Fin.last w) = 0
      rw [Matrix.sub_apply, cornerCast _ (O.zero_corners _ hi.1 hi.2),
        show Cp 0 (Fin.last w) = 0 from cornerCast _ hzR, sub_self]
    · simp [X, hi]
  have hL := O.first.hH
  rw [O.mate] at hL
  have h0L := O.first.h0H
  have hlastL := O.first.hlastH
  obtain ⟨hLt, h0t, _⟩ := board_antiT hL h0L hlastL
  have hU1 : constantCoeff (unitU m L jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0L)
  have hU2 : constantCoeff (unitU m (antiT L) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hLt.row_eq_zero 0 h0t)
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := hU1 ▸ one_ne_zero
  have hUt : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := hU2 ▸ one_ne_zero
  have hwt : wt (Fin.last w) = 1 := by
    simp only [wt, rhoRow, Fin.val_last, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, W, bW,
      map_mul, constantCoeff_jtSeries, hU1, hU2, mul_one]
  have refl {a b : ℕ} (hab : a + (w + 1) + b = m + 1)
      (ha : IsCut L a) (ha' : IsCut L (a + (w + 1)))
      (hb : IsCut (antiT L) b) (hb' : IsCut (antiT L) (b + (w + 1))) :
      pB m (antiT L) b w = adjoint wt (pB m L a w) := by
    change _ = adjoint (headCoefficientWeight W w) _
    rw [CellWideGap.adjoint_eq_adj]
    exact blk_projOp_antiT_adj hab ha ha' hb hb' hU hUt
  have castCuts {i : ℕ} (h : HeadCuts Q p w i) :
      IsCut L (i * p) ∧ IsCut L (i * p + (w + 1)) ∧
        IsCut (antiT L) (i * p) ∧ IsCut (antiT L) (i * p + (w + 1)) := by
    refine ⟨(Compensation.isCut_cast e _ _).mpr h.1,
      (Compensation.isCut_cast e _ _).mpr h.2.1, ?_, ?_⟩
    · change IsCut (antiT (e ▸ Prof.properPaddedInverse Q)) _
      rw [Strip.antiT_cast]
      exact (Compensation.isCut_cast e _ _).mpr h.2.2.1
    · change IsCut (antiT (e ▸ Prof.properPaddedInverse Q)) _
      rw [Strip.antiT_cast]
      exact (Compensation.isCut_cast e _ _).mpr h.2.2.2
  obtain ⟨a₁, a₁', g₁, g₁'⟩ := castCuts cQ1
  obtain ⟨aR, aR', gR, gR'⟩ := castCuts cQR
  simp only [one_mul] at a₁ a₁' g₁ g₁'
  have hsum : (M - 1) * p + p = M * p := calc
    _ = (M - 1 + 1) * p := by rw [Nat.add_mul, one_mul]
    _ = _ := by rw [show M - 1 + 1 = M by omega]
  have hRefP : Cm = adjoint wt B₁ := refl (by omega) a₁ a₁' gR gR'
  have hRefM : pB m (antiT L) p w = adjoint wt Cp := refl (by omega) aR aR' g₁ g₁'
  have cmT : IsCut (antiT L) (M * p) :=
    Ribbon.isCut_antiT_of L (by omega) (by rwa [show m + 1 - M * p = w + 1 by omega])
  have cmT' : IsCut (antiT L) (M * p + (w + 1)) := by
    rw [show M * p + (w + 1) = m + 1 by omega]
    intro i j _ hj
    exact ext_of_ge_right _ hj i
  have ht : Tm = adjoint wt A := by
    have h := refl (a := 0) (b := M * p) (by omega) (Strip.isCut_zero' L) (by simpa using c0)
      cmT cmT'
    exact h
  have hA : A = adjoint wt Tm := by rw [ht, adjoint_adjoint hwt]
  let L₁ := blk L p p (w + 1)
  let Lᵣ := blk L ((M - 1) * p) ((M - 1) * p) (w + 1)
  let U := unitU m L jtSeries
  have hB₁ : B₁ = projOpOf L₁ jtSeries U := blk_projOpOf L jtSeries U (by omega) a₁ a₁'
  have hCp : Cp = projOpOf Lᵣ jtSeries U := blk_projOpOf L jtSeries U (by omega) aR aR'
  have hpair1 : pB m (antiT L) p w = Cm - Xn 1 := by
    simpa only [Xn, Cp, Cm, one_mul] using hpaired 1 le_rfl (by omega)
  apply finish
  refine cell_projected_admission_of_free_run (H := jtSeries) (U := U) (L := L₁) (L' := Lᵣ)
    (A := A) (T := T) (Tminus := Tm) (Cminus := Cm)
    (by rw [constantCoeff_jtSeries]; exact one_ne_zero) hU
    (isPaddedInverse_blk hL (by omega) a₁ a₁') (isPaddedInverse_blk hL (by omega) aR aR')
    hwt X (by simp [X]) (by simp [X]; omega) ?_ ?_ ?_ hA hxcorner ?_ ?_ ?_ ?_ ?_
  · simp only [hx1, Xn, one_mul]
    change B₁ - Cp = _
    rw [hB₁, hCp]
  · rw [← hB₁, hRefP, adjoint_adjoint hwt]
  · rw [hx1, ← hpair1, hRefM, hCp]
  · intro i hi hi' u
    have h1 : 1 ≤ i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
    have h2 : i.val < k := by
      by_contra! h
      exact hi' (Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega))
    rw [← hCp, hx i hi hi']
    exact hself i.val h1 h2 u
  · rw [← hCp]
    exact hin
  · rw [← hCp]
    exact hout
  · simpa only [← hB₁] using hplus
  · rwa [hx1, ← hpair1]

end SkewRestorationTensor
