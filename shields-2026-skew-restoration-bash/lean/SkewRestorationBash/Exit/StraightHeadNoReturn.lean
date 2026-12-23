/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadOccupied
import SkewRestorationBash.Exit.StraightHeadBudget

/-!
# The head-only budget without central return

The product of the mate's vacant central windows is `c ^ (M - r)` by the aggregate central
identity and the occupied boards, and the first and last central windows multiply to `c ^ 2` by
the pair identity at the first position.  The head-only budget then follows with no hypothesis on
the mate's individual central boards.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- A vacant central window of a diagram is the determinant of any central reading board there. -/
theorem vacant_window_eq_board {D : Diagram} (hD : IsConnectedSkew D) {n M p w₀ d j : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hN : n + 1 = M * p + w₀)
    (hp : w₀ + 1 + (d + 1) = p) (hj : j < M)
    (hG : GridBoundaryReturn D (j * p) (p + w₀) (w₀ + 1) ∧ GridBoundaryReturn D (j * p) (p + w₀) p)
    (hv : ¬ PlacedPositiveComponent (chartBeta D) (j * p) (j * p + (p + w₀)))
    {hA : j * p + (w₀ + 1) + (d + 1) ≤ n + 1} (B : CentralReadingBoard hT hA) :
    properWindowDet (cellProfile D).2 hT (headCutSeq p w₀ (2 * j + 1))
      (headCutSeq p w₀ (2 * j + 2)) = B.board.det := by
  have h1 : headCutSeq p w₀ (2 * j + 1) = j * p + (w₀ + 1) := by
    rw [headCutSeq_odd]; ring
  have h2 : headCutSeq p w₀ (2 * j + 2) = j * p + (w₀ + 1) + (d + 1) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by ring, headCutSeq_even]
    have : (j + 1) * p = j * p + p := by ring
    omega
  have cut1 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hT i).val) (j * p + (w₀ + 1)) :=
    properFlags_cut hT (by
      have := actual_vacant_grid_cut' hG.1 hv
      simpa [Nat.add_assoc] using this)
  have cut2 : HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hT i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hT i).val) (j * p + (w₀ + 1) + (d + 1)) :=
    properFlags_cut hT (by
      have := actual_vacant_grid_cut' hG.2 hv
      have e : j * p + p = j * p + (w₀ + 1) + (d + 1) := by omega
      rw [← e]; exact this)
  unfold properWindowDet
  rw [h1, h2]
  exact central_window_det_eq_board B (window_balanced_of_cuts cut1 cut2)

open scoped Classical in
theorem cells_head_budget_det_noreturn {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTFr : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a b : CohField)
    (hprodF : ∏ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) =
        a ^ ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card *
          b ^ ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card) :
      ∏ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        properWindowDet (cellProfile H).2 hTH (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) =
        a ^ ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card *
          b ^ ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card := by
  set p := η.period.toNat with hpdef
  set w₀ := η.width with hwdef
  set M := span C with hMdef
  set c : CohField := completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
    p w₀).detA with hcdef
  have hc : c ≠ 0 := fun h => SkewCoframeRigidity.CapRecognition.WeakCap.detA_ne_zero _
    (completeIntoCohField_injective' (h.trans (map_zero _).symm))
  have hgridH : ∀ j, j < M → GridBoundaryReturn H (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn H (j * p) (p + w₀) p := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨h1.2.1, h2.2.1⟩
  obtain ⟨q, hbd, hprod⟩ := cells_central_aggregate hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw
    hTH hTF hTHr hTFr
  have occ_lt : ∀ j, PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)) →
      j + 1 < M := by
    intro j hj
    have h := placed_end_lt hH hspan hj
    by_contra hge
    have : M * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (by omega)
    have e : (j + 1) * p = j * p + p := by ring
    omega
  have occ0 : ¬ PlacedPositiveComponent (chartBeta H) (0 * p) (0 * p + (p + w₀)) := by
    intro h
    have := cellsStart_zero H p (p + w₀)
    rw [cellsStartIndicator_eq_ite, if_pos h] at this
    omega
  have occM1 : ¬ PlacedPositiveComponent (chartBeta H) ((M - 1) * p) ((M - 1) * p + (p + w₀)) := by
    intro h
    have := occ_lt _ h
    omega
  -- occupied boards and vacant windows
  have hocc : ∀ j, j < M →
      PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)) → q j = c := by
    intro j hj hP
    obtain ⟨hA, B, hB⟩ := hbd j hj
    rw [← hB]
    exact (occupied_central_board_det hη hq hC hC₂ hd hH hwhole hspan hp hTH hP B).1
  have hvac : ∀ j, j < M → ¬ PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)) →
      properWindowDet (cellProfile H).2 hTH (headCutSeq p w₀ (2 * j + 1))
        (headCutSeq p w₀ (2 * j + 2)) = q j := by
    intro j hj hv
    obtain ⟨hA, B, hB⟩ := hbd j hj
    rw [← hB]
    exact vacant_window_eq_board hH hTH hN hp hj (hgridH j hj) hv B
  have hsplit := Finset.prod_filter_mul_prod_filter_not (Finset.range M)
    (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))) q
  have rH : ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
      (j * p) (j * p + (p + w₀)))).card = (SkewRibbonPeriod.interior C).card :=
    occupied_slots_card hη hq hC hC₂ hd hne hH hwhole (hspan.trans hN)
  have cH' := Finset.card_filter_add_card_filter_not (s := Finset.range M)
    (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)))
  rw [Finset.card_range] at cH'
  have hoccprod : ∏ j ∈ (Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
      (j * p) (j * p + (p + w₀))), q j =
      c ^ ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀)))).card :=
    Finset.prod_eq_pow_card fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact hocc j (Finset.mem_range.mp hj1) hj2
  have hvq : ∏ j ∈ (Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
      (j * p) (j * p + (p + w₀))), q j =
      c ^ ((Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀)))).card := by
    rw [hoccprod, hprod] at hsplit
    have hMeq : M = ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀)))).card + ((Finset.range M).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)))).card := cH'.symm
    have hcancel : c ^ ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀)))).card ≠ 0 := pow_ne_zero _ hc
    apply mul_left_cancel₀ hcancel
    rw [hsplit, ← pow_add, ← hMeq]
  refine cells_head_budget_det_of hη hq hC hC₂ hd hne hH hwhole hM hspan (by omega) hN hw hTH hTF ?_ ?_ a b
    hprodF
  · rw [← hvq]
    exact Finset.prod_congr rfl fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact hvac j (Finset.mem_range.mp hj1) hj2
  · have h0 := hvac 0 (by omega) occ0
    have h1 := hvac (M - 1) (by omega) occM1
    obtain ⟨hA0, B0, hB0⟩ := hbd 0 (by omega)
    obtain ⟨hA1, B1, hB1⟩ := hbd (M - 1) (by omega)
    have hid := cells_central_det_identity hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw hTH hTF
      hTHr hTFr (j := 0) (by omega) (hA := hA0) (hB := by simpa using hA1) B0 (by simpa using B1)
    rw [h0, h1, ← hB0, ← hB1]
    simpa [hcdef, sq] using hid

end SkewRestorationBash
