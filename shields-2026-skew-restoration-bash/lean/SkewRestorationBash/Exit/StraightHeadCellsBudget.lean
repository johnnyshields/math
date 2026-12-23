/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBudgetHeads
import SkewRestorationBash.Exit.StraightHeadCentralConst
import SkewRestorationBash.Exit.StraightHeadSlotCentral

/-!
# The free-head products of the pure-cell source and its mate agree

Every vacant central window of the source and of the mate is the same constant, and every placed
child window is the same constant, so the equality of the proper determinants leaves the free-head
products equal.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

open SkewCoframeRigidity.CapRecognition in
theorem middle_slots_nogap {r : ℕ} (B : WeakCap r) (p w : ℕ) (hpw : p = w + 1) :
    (middleSlots B p w).card = 0 := by
  refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun i hi => ?_)
  simp only [middleSlots, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  omega

open SkewCoframeRigidity.CapRecognition in
theorem middle_cap_detA_nogap {r : ℕ} (B : WeakCap r) (p w : ℕ) (hpw : p = w + 1) :
    completeIntoCohField (middleWeakCap B p w).detA = 1 := by
  have h0 := middle_slots_nogap B p w hpw
  haveI : IsEmpty (Fin (middleSlots B p w).card) := ⟨fun i => by have := i.isLt; omega⟩
  unfold WeakCap.detA
  rw [Matrix.det_isEmpty, map_one]

/-- A vacant central window of any diagram with the source's Schur function is the constant. -/
theorem vacant_central_window_const {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C))
    {n : ℕ} (hM : 2 ≤ span C) (hspan : span D = n + 1)
    (hp : η.width + 1 ≤ η.period.toNat)
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hN : n + 1 = span C * η.period.toNat + η.width)
    (hG : ∀ j, j < span C → GridBoundaryReturn D (j * η.period.toNat) (η.period.toNat + η.width)
        (η.width + 1) ∧
      GridBoundaryReturn D (j * η.period.toNat) (η.period.toNat + η.width) η.period.toNat)
    {j : ℕ} (hj : j < span C)
    (hv : ¬ PlacedPositiveComponent (chartBeta D) (j * η.period.toNat)
      (j * η.period.toNat + (η.period.toNat + η.width))) :
    properWindowDet (cellProfile D).2 hT (headCutSeq η.period.toNat η.width (2 * j + 1))
      (headCutSeq η.period.toNat η.width (2 * j + 2)) =
      completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
        η.period.toNat η.width).detA := by
  set p := η.period.toNat with hpdef
  set w₀ := η.width with hwdef
  by_cases hgap : w₀ + 1 < p
  swap
  · have hpe : p = w₀ + 1 := by omega
    have e1 : headCutSeq p w₀ (2 * j + 1) = j * p + (w₀ + 1) := by
      rw [headCutSeq_odd]; ring
    have e2 : headCutSeq p w₀ (2 * j + 2) = j * p + (w₀ + 1) := by
      rw [show 2 * j + 2 = 2 * (j + 1) by ring, headCutSeq_even]
      have : (j + 1) * p = j * p + p := by ring
      omega
    rw [e1, e2, middle_cap_detA_nogap _ p w₀ hpe]
    exact properWindowDet_empty _ _ (fun i h => by omega)
  obtain ⟨d, hdd⟩ : ∃ d, w₀ + 1 + (d + 1) = p := ⟨p - w₀ - 2, by omega⟩
  have hA : j * p + (w₀ + 1) + (d + 1) ≤ n + 1 := by
    have : (j + 1) * p ≤ span C * p := Nat.mul_le_mul_right _ hj
    have h2 : (j + 1) * p = j * p + p := by ring
    omega
  have h1 : headCutSeq p w₀ (2 * j + 1) = j * p + (w₀ + 1) := by
    rw [headCutSeq_odd]; ring
  have h2 : headCutSeq p w₀ (2 * j + 2) = j * p + (w₀ + 1) + (d + 1) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring, headCutSeq_even]
    have : (j + 1) * p = j * p + p := by ring
    omega
  have cut1 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hT i).val) (j * p + (w₀ + 1)) :=
    properFlags_cut hT (by
      have := actual_vacant_grid_cut' (hG j hj).1 hv
      simpa [Nat.add_assoc] using this)
  have cut2 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hT i).val) (j * p + (w₀ + 1) + (d + 1)) :=
    properFlags_cut hT (by
      have := actual_vacant_grid_cut' (hG j hj).2 hv
      have e : j * p + p = j * p + (w₀ + 1) + (d + 1) := by omega
      rw [← e]; exact this)
  rw [h1, h2]
  exact central_window_const hη hq hC hC₂ hd hne hD hwhole hM hspan hdd hT hj hA
    (window_balanced_of_cuts cut1 cut2)

open scoped Classical in
/-- The free-head windows of the pure-cell mate have the same product as those of its source, given
the product of its vacant central windows. -/
theorem cells_free_heads_prod_eq_of_vac {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 ≤ η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hvH : ∏ j ∈ (Finset.range (span C)).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))),
      properWindowDet (cellProfile H).2 hTH (headCutSeq η.period.toNat η.width (2 * j + 1))
        (headCutSeq η.period.toNat η.width (2 * j + 2)) =
      (completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
        η.period.toNat η.width).detA) ^ ((Finset.range (span C)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)))).card) :
    ∏ s ∈ (Finset.range (2 * span C + 1)).filter
        (fun s => ¬ slotSkipped (fun j => PlacedPositiveComponent (chartBeta H)
          (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))) s ∧
          s % 2 = 0 ∧ ¬ PlacedPositiveComponent (chartBeta H) ((s / 2) * η.period.toNat)
            ((s / 2) * η.period.toNat + (η.period.toNat + η.width))),
        slotWin H (cellProfile H).2 hTH η.period.toNat η.width s =
      ∏ s ∈ (Finset.range (2 * span C + 1)).filter
        (fun s => ¬ slotSkipped (fun j => PlacedPositiveComponent (chartBeta (η.compose C))
          (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))) s ∧
          s % 2 = 0 ∧ ¬ PlacedPositiveComponent (chartBeta (η.compose C))
            ((s / 2) * η.period.toNat) ((s / 2) * η.period.toNat + (η.period.toNat + η.width))),
        slotWin (η.compose C) (cellProfile (η.compose C)).2 hTF η.period.toNat η.width s := by
  have hF : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact span_eq_of_cellSchur_eq hF hH hwhole.symm
  have hgrid : ∀ j, j < span C →
      (GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          (η.width + 1) ∧
        GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          η.period.toNat) ∧
      (GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) (η.width + 1) ∧
        GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) η.period.toNat) := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨⟨h1.1.1, h2.1.1⟩, ⟨h1.2.1, h2.2.1⟩⟩
  refine slot_heads_cancel (r := (SkewRibbonPeriod.interior C).card) hF hH hTH hTF hN hw (fun j hj => (hgrid j hj).2)
    (fun j hj => (hgrid j hj).1)
    (completeIntoCohField (cellSchur η.E))
    (completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
      η.period.toNat η.width).detA)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j hj hP
    have := placed_child_window_const hη hC hC₂ hd hH hwhole hspan hTH hP
    rw [show (j + 1) * η.period.toNat + η.width + 1 =
      j * η.period.toNat + (η.period.toNat + η.width + 1) by ring]
    exact this
  · intro j hj hP
    have := placed_child_window_const hη hC hC₂ hd hF rfl hspanF hTF hP
    rw [show (j + 1) * η.period.toNat + η.width + 1 =
      j * η.period.toNat + (η.period.toNat + η.width + 1) by ring]
    exact this
  · exact hvH
  · intro j hj hv
    exact vacant_central_window_const hη hq hC hC₂ hd hne hF rfl hM hspanF hp hTF hN
      (fun j hj => (hgrid j hj).1) hj hv
  · exact occupied_slots_card hη hq hC hC₂ hd hne hH hwhole (hspan.trans hN)
  · exact occupied_slots_card hη hq hC hC₂ hd hne hF rfl (hspanF.trans hN)
  · exact proper_square_det_eq_of_cellSchur_eq hF hH hwhole.symm hTF hTH



open scoped Classical in
/-- The free-head windows of the pure-cell mate have the same product as those of its source. -/
theorem cells_free_heads_prod_eq {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 ≤ η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ∏ s ∈ (Finset.range (2 * span C + 1)).filter
        (fun s => ¬ slotSkipped (fun j => PlacedPositiveComponent (chartBeta H)
          (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))) s ∧
          s % 2 = 0 ∧ ¬ PlacedPositiveComponent (chartBeta H) ((s / 2) * η.period.toNat)
            ((s / 2) * η.period.toNat + (η.period.toNat + η.width))),
        slotWin H (cellProfile H).2 hTH η.period.toNat η.width s =
      ∏ s ∈ (Finset.range (2 * span C + 1)).filter
        (fun s => ¬ slotSkipped (fun j => PlacedPositiveComponent (chartBeta (η.compose C))
          (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))) s ∧
          s % 2 = 0 ∧ ¬ PlacedPositiveComponent (chartBeta (η.compose C))
            ((s / 2) * η.period.toNat) ((s / 2) * η.period.toNat + (η.period.toNat + η.width))),
        slotWin (η.compose C) (cellProfile (η.compose C)).2 hTF η.period.toNat η.width s := by
  have hgrid : ∀ j, j < span C →
      GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) (η.width + 1) ∧
        GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) η.period.toNat := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨h1.2.1, h2.2.1⟩
  exact cells_free_heads_prod_eq_of_vac hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw hTH hTF
    (Finset.prod_eq_pow_card fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact vacant_central_window_const hη hq hC hC₂ hd hne hH hwhole hM hspan hp hTH hN
        hgrid (Finset.mem_range.mp hj1) hj2)

end SkewRestorationBash
