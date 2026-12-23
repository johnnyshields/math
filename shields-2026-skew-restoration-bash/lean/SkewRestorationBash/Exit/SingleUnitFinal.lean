/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleUnitCount
import SkewRestorationBash.Exit.SingleInventoryFinal

/-!
# The unit count at a grid with no positive head

At a grid `j p` a reading of a parent has a *genuine unit* when it has a proper row of value `j p`.
When no positive head begins there, the original whole fixes the number of units across the two
readings: the difference of the two current response sums lies in the field of the raws below
`j p`, and differentiation in `h_{j p}` counts the units.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response Hprod HeadCoeff Bridge MvPolynomial
  SkewCoframeRigidity SkewCofactorIndependence PeriodBand BandUnion

/-- A reading of `D` has a genuine unit at the grid `j`: a proper row at `j p`. -/
def HasUnit (ω : MarkedInner) (D : Diagram) (j : ℕ) : Prop :=
  ∃ i : Fin (cellProfile D).1, (cellProfile D).2.xi i.succ = (j : ℤ) * ω.period

/-- The number of genuine units at the grid `j` across the two directed readings. -/
noncomputable def unitCount (ω : MarkedInner) (D : Diagram) (j : ℕ) : ℕ := by
  classical
  exact (if HasUnit ω D j then 1 else 0) + (if HasUnit ω.rotate (rotate D) j then 1 else 0)

open Classical in
/-- One reading with no positive head: the derivative in `h_{j p}` of the coefficient of
`z^{j p}` is minus one if the reading has a unit and zero otherwise. -/
theorem end_unit_gradient {ω : MarkedInner} (hper : 0 < ω.period) {D : Diagram}
    (hD : IsConnectedSkew D) {j : ℕ} (hj : 0 < j) (hadm : BandsFeasible ω.period.toNat D j)
    {N0 : ℕ} (hN : (cellProfile D).2.xi 0 = ((N0 + 1 : ℕ) : ℤ))
    (hjn : j * ω.period.toNat ≤ N0) (hnone : currentHeads ω D j = ∅)
    (L : ℕ+) (hL : (L : ℕ) = j * ω.period.toNat) :
    gradK L ((profileForwardCoframe (cellProfile D).2).coeff (j * ω.period.toNat)) =
      -(if HasUnit ω D j then (1 : LamK) else 0) := by
  have hp : 0 < ω.period.toNat := by omega
  have hperZ : ω.period = ((ω.period.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hper.le).symm
  have hnone' : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior D),
      minContent Y ≠ minContent D + ((j * ω.period.toNat : ℕ) : ℤ) := fun Y hY heq => by
    have : Y ∈ currentHeads ω D j := mem_currentHeads.mpr ⟨hY, by rw [hperZ]; push_cast at heq ⊢; exact heq⟩
    rw [hnone] at this; simp at this
  obtain ⟨hc0, hc1⟩ := cuts_of_no_head hp hD hj hadm hN hjn hnone'
  have hc0' : ∀ i : Fin (cellProfile D).1, (cellProfile D).2.xi i.succ < ((L : ℕ) : ℤ) ↔
      (cellProfile D).2.zeta i.castSucc < ((L : ℕ) : ℤ) := by rw [hL]; exact hc0
  have hc1' : ∀ i : Fin (cellProfile D).1, (cellProfile D).2.xi i.succ < ((L : ℕ) : ℤ) + 1 ↔
      (cellProfile D).2.zeta i.castSucc < ((L : ℕ) : ℤ) + 1 := by
    intro i; have := hc1 i; rw [hL]; push_cast at this; exact this
  have hHU : HasUnit ω D j ↔ ∃ i : Fin (cellProfile D).1,
      (cellProfile D).2.xi i.succ = ((L : ℕ) : ℤ) := by
    unfold HasUnit; rw [hL, hperZ]; push_cast; rfl
  rw [← hL]
  by_cases hu : HasUnit ω D j
  · rw [if_pos hu, hL]
    rw [← hL]
    exact unit_coeff_gradient (cellProfile D).2 L hc0' hc1' (hHU.mp hu)
  · rw [if_neg hu, neg_zero]
    exact no_unit_coeff_gradient (cellProfile D).2 L hc1' (fun i hi => hu (hHU.mpr ⟨i, hi⟩))

theorem hasUnit_bounds {ω : MarkedInner} {D : Diagram} {j : ℕ} (h : HasUnit ω D j) :
    0 < (j : ℤ) * ω.period ∧ (j : ℤ) * ω.period < (cellProfile D).2.xi 0 := by
  obtain ⟨i, hi⟩ := h
  have h1 := (cellProfile D).2.xi_strictAnti (Fin.succ_pos i)
  have h2 := (cellProfile D).2.xi_pos i.succ
  omega

theorem heads_empty_of_span_zero {ω : MarkedInner} {D : Diagram} (hD : IsConnectedSkew D) {j : ℕ}
    (h : bothEndsSpan ω D j = 0) :
    currentHeads ω D j = ∅ ∧ currentHeads ω.rotate (rotate D) j = ∅ := by
  classical
  have hDr : IsConnectedSkew (rotate D) := isConnectedSkew_rotate hD
  have hspan1 : ∀ (ω' : MarkedInner) (D' : Diagram), IsConnectedSkew D' →
      ∀ Y ∈ currentHeads ω' D' j, 1 ≤ span Y := by
    intro ω' D' hD' Y hY
    have := SkewGluing.span_pos (isConnectedSkew_component (CornerGluing.IsSkew.interior hD'.1)
      (mem_currentHeads.mp hY).1)
    omega
  refine ⟨Finset.eq_empty_of_forall_notMem fun Y hY => ?_,
    Finset.eq_empty_of_forall_notMem fun Y hY => ?_⟩
  · have := hspan1 ω D hD Y hY
    have := span_le_greatestHeadSpan hY
    unfold bothEndsSpan at h; omega
  · have := hspan1 _ _ hDr Y hY
    have := span_le_greatestHeadSpan hY
    unfold bothEndsSpan at h; omega

/-- **The unit count at a grid with no positive head** (`hi:head-inventory`: "If all source
current heads are nonpositive, it fixes the number of units"). -/
theorem currentUnitCount (ω : MarkedInner) (j : ℕ) {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H) (hAdm : Feasible ω j F H)
    (hnoF : bothEndsSpan ω F j = 0) : unitCount ω F j = unitCount ω H j := by
  classical
  have hnoH : bothEndsSpan ω H j = 0 :=
    ((currentHeadInventory_of_feasible ω j hF hH hS hAdm).1).symm.trans hnoF
  obtain ⟨eF, eFr⟩ := heads_empty_of_span_zero hF hnoF
  obtain ⟨eH, eHr⟩ := heads_empty_of_span_zero hH hnoH
  have hFr : IsConnectedSkew (rotate F) := isConnectedSkew_rotate hF
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hspH := SkewRibbonPeriod.span_eq_xi_zero hH
  have hspF := SkewRibbonPeriod.span_eq_xi_zero hF
  have hspHr := SkewRibbonPeriod.span_eq_xi_zero hHr
  have hspFr := SkewRibbonPeriod.span_eq_xi_zero hFr
  have hsp : span F = span H := span_eq_of_cellSchur_eq hF hH hS
  have hpH : 0 < span H := by have := SkewGluing.span_pos hH; omega
  have hNH : (cellProfile H).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by rw [← hspH]; omega
  have hNF : (cellProfile F).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← hspF, hsp]; omega
  have hNHr : (cellProfile (rotate H)).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← hspHr, span_rotate]; omega
  have hNFr : (cellProfile (rotate F)).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← hspFr, span_rotate, hsp]; omega
  by_cases hmain : 0 < ω.period ∧ 0 < j ∧ j * ω.period.toNat ≤ span H - 1
  swap
  · -- no reading has a unit
    have hno : ∀ D : Diagram, ∀ ω' : MarkedInner, ω'.period = ω.period →
        (cellProfile D).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) → ¬ HasUnit ω' D j := by
      intro D ω' hω hN hu
      obtain ⟨h1, h2⟩ := hasUnit_bounds hu
      rw [hω] at h1 h2
      rw [hN] at h2
      apply hmain
      have hper : 0 < ω.period := by
        by_contra hh
        have : (j : ℤ) * ω.period ≤ 0 := by nlinarith [(Nat.cast_nonneg j : (0 : ℤ) ≤ j)]
        omega
      have hj : 0 < j := by
        by_contra hh
        have : j = 0 := by omega
        subst this; simp at h1
      refine ⟨hper, hj, ?_⟩
      have hz : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hper.le
      have : ((j * ω.period.toNat : ℕ) : ℤ) < ((span H - 1 + 1 : ℕ) : ℤ) := by
        push_cast; rw [hz]; exact h2
      omega
    unfold unitCount
    have a1 := hno F ω rfl hNF
    have a2 := hno (rotate F) ω.rotate (MarkedInner.period_rotate ω) hNFr
    have a3 := hno H ω rfl hNH
    have a4 := hno (rotate H) ω.rotate (MarkedInner.period_rotate ω) hNHr
    simp [a1, a2, a3, a4]
  obtain ⟨hper, hj, hjn⟩ := hmain
  have hperR : 0 < ω.rotate.period := by rw [MarkedInner.period_rotate]; exact hper
  have hp : 0 < ω.period.toNat := by omega
  have hjp : 0 < j * ω.period.toNat := Nat.mul_pos hj hp
  let L : ℕ+ := ⟨j * ω.period.toNat, hjp⟩
  have hL : (L : ℕ) = j * ω.period.toNat := rfl
  have gF := end_unit_gradient hper hF hj hAdm.1 hNF hjn eF L hL
  have gH := end_unit_gradient hper hH hj hAdm.2.1 hNH hjn eH L hL
  have gFr := end_unit_gradient (ω := ω.rotate) hperR hFr hj hAdm.2.2.1 hNFr
    (by rw [MarkedInner.period_rotate]; exact hjn) eFr L (by rw [MarkedInner.period_rotate]; exact hL)
  have gHr := end_unit_gradient (ω := ω.rotate) hperR hHr hj hAdm.2.2.2 hNHr
    (by rw [MarkedInner.period_rotate]; exact hjn) eHr L (by rw [MarkedInner.period_rotate]; exact hL)
  rw [MarkedInner.period_rotate] at gFr gHr
  have hA : (((span H : ℕ)) : ℤ) = (cellProfile H).2.xi 0 := hspH
  have hB : (((span H : ℕ)) : ℤ) = (cellProfile F).2.xi 0 := by rw [← hsp]; exact hspF
  have hschur : (cellProfile H).2.schur = (cellProfile F).2.schur := by
    rw [← cellSchur_of_isConnectedSkew hH, ← cellSchur_of_isConnectedSkew hF, hS]
  have hmid : ∀ a, 0 < a → a < j * ω.period.toNat →
      InVars (rawsBelow (j * ω.period.toNat)) ((profileForwardCoframe (cellProfile H).2).coeff a) ∧
        InVars (rawsBelow (j * ω.period.toNat))
          ((profileReflectedCoframe (cellProfile H).2).coeff a) ∧
        InVars (rawsBelow (j * ω.period.toNat)) ((profileForwardCoframe (cellProfile F).2).coeff a) ∧
        InVars (rawsBelow (j * ω.period.toNat))
          ((profileReflectedCoframe (cellProfile F).2).coeff a) := by
    intro a _ ha
    rw [reflected_coframe_eq_rotate hH, reflected_coframe_eq_rotate hF]
    exact ⟨lower_coeff_inVars hp hH hj hAdm.2.1 hNH hjn a ha,
      lower_coeff_inVars (p := ω.period.toNat) hp hHr hj hAdm.2.2.2 hNHr hjn a ha,
      lower_coeff_inVars hp hF hj hAdm.1 hNF hjn a ha,
      lower_coeff_inVars (p := ω.period.toNat) hp hFr hj hAdm.2.2.1 hNFr hjn a ha⟩
  have hresp := response_step (cellProfile H).2 (cellProfile F).2 ⟨span H, hpH⟩ hA hB hschur
    hjp (by simp only [PNat.mk_coe]; omega) hmid
  have hd := hresp.gradK_eq_zero_of_le L (by simp [L])
  rw [map_sub, map_add, map_add, reflected_coframe_eq_rotate hH, reflected_coframe_eq_rotate hF,
    gH, gHr, gF, gFr] at hd
  unfold unitCount
  by_cases u1 : HasUnit ω F j <;> by_cases u2 : HasUnit ω.rotate (rotate F) j <;>
    by_cases u3 : HasUnit ω H j <;> by_cases u4 : HasUnit ω.rotate (rotate H) j <;>
    simp [u1, u2, u3, u4] at hd ⊢ <;> first | omega | (norm_num at hd) | skip

end SkewRestorationBash
