/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadFreeEval
import SkewRestorationBash.Exit.StraightHeadFreeSplit
import SkewRestorationBash.Exit.StraightHeadEndHeads
import SkewRestorationBash.Exit.StraightHeadCellsBudget

/-!
# The head-only budget of the pure-cell mate (determinant clause)

The interior free heads of the mate multiply to `a ^ u * b ^ z`, where `a`, `b` are the window
determinants at a grid with coarse bits `(1,1)` and `(0,0)` and `u`, `z` count those grids.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

open scoped Classical in
theorem cells_head_budget_det_of {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 ≤ η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hvacH : ∏ j ∈ (Finset.range (span C)).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))),
      properWindowDet (cellProfile H).2 hTH (headCutSeq η.period.toNat η.width (2 * j + 1))
        (headCutSeq η.period.toNat η.width (2 * j + 2)) =
      (completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
        η.period.toNat η.width).detA) ^ ((Finset.range (span C)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)))).card)
    (hendH : properWindowDet (cellProfile H).2 hTH
        (headCutSeq η.period.toNat η.width (2 * 0 + 1))
        (headCutSeq η.period.toNat η.width (2 * 0 + 2)) *
      properWindowDet (cellProfile H).2 hTH
        (headCutSeq η.period.toNat η.width (2 * (span C - 1) + 1))
        (headCutSeq η.period.toNat η.width (2 * (span C - 1) + 2)) =
      completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
        η.period.toNat η.width).detA *
      completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
        η.period.toNat η.width).detA)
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
  have hF : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hspanF : span (η.compose C) = n + 1 := by
    rw [← hspan]; exact span_eq_of_cellSchur_eq hF hH hwhole.symm
  have hgrid : ∀ j, j < span C →
      (GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          (η.width + 1) ∧
        GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          η.period.toNat) ∧
      (GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) (η.width + 1) ∧
        GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) η.period.toNat) ∧
      (GridBoundaryReturn (rotate (η.compose C)) (j * η.period.toNat)
          (η.period.toNat + η.width) η.period.toNat ∧
        GridBoundaryReturn (rotate H) (j * η.period.toNat) (η.period.toNat + η.width)
          η.period.toNat) := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨⟨h1.1.1, h2.1.1⟩, ⟨h1.2.1, h2.2.1⟩, ⟨h2.1.2, h2.2.2⟩⟩
  rw [← hprodF]
  set p := η.period.toNat with hpdef
  set w₀ := η.width with hwdef
  set M := span C with hMdef
  -- vacancy at the ends
  have occ_lt : ∀ D : Diagram, IsConnectedSkew D → span D = n + 1 → ∀ j,
      PlacedPositiveComponent (chartBeta D) (j * p) (j * p + (p + w₀)) → j + 1 < M := by
    intro D hD hsD j hj
    have h := placed_end_lt hD hsD hj
    by_contra hge
    have : M * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (by omega)
    have e : (j + 1) * p = j * p + p := by ring
    omega
  have occ0 : ∀ D : Diagram, ¬ PlacedPositiveComponent (chartBeta D) (0 * p) (0 * p + (p + w₀)) := by
    intro D h
    have := cellsStart_zero D p (p + w₀)
    rw [cellsStartIndicator_eq_ite, if_pos h] at this
    omega
  obtain ⟨n', hn'⟩ : ∃ n', p = n' + 1 := ⟨p - 1, by have := hη.period_pos; omega⟩
  have vacM1 : ∀ D : Diagram, IsConnectedSkew D → span D = n + 1 →
      ¬ PlacedPositiveComponent (chartBeta D) ((M - 1) * p) ((M - 1) * p + (p + w₀)) := by
    intro D hD hsD h
    have := occ_lt D hD hsD (M - 1) h
    omega
  have vacM : ∀ D : Diagram, IsConnectedSkew D → span D = n + 1 →
      ¬ PlacedPositiveComponent (chartBeta D) (M * p) (M * p + (p + w₀)) := by
    intro D hD hsD h
    have := occ_lt D hD hsD M h
    omega
  have e1 : (M - 1) * p + p = M * p := by
    obtain ⟨m, hm⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    rw [hm]; simp only [Nat.add_sub_cancel]; ring
  -- the four cuts at the head boundaries of a diagram
  have cuts : ∀ (D : Diagram) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      IsConnectedSkew D → span D = n + 1 →
      (∀ j, j < M → GridBoundaryReturn D (j * p) (p + w₀) (w₀ + 1) ∧
        GridBoundaryReturn D (j * p) (p + w₀) p) →
      ∀ L ∈ [w₀ + 1, n' + 1, (M - 1) * (n' + 1) + w₀ + 1, M * (n' + 1)], ∀ i,
        (wholeProperRows (cellProfile D).2 hT i).val < L ↔
          (wholeProperCols (cellProfile D).2 hT i).val < L := by
    intro D hT hD hsD hG L hL i
    have o0 := occ0 D
    have oM1 := vacM1 D hD hsD
    have g0 := hG 0 (by omega)
    have gM := hG (M - 1) (by omega)
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · have := actual_vacant_grid_cut' g0.1 o0
      simpa using properFlags_cut hT this i
    · have := actual_vacant_grid_cut' g0.2 o0
      rw [← hn']
      simpa using properFlags_cut hT this i
    · have := actual_vacant_grid_cut' gM.1 oM1
      rw [← hn']
      have := properFlags_cut hT this i
      simpa [Nat.add_assoc] using this
    · have := actual_vacant_grid_cut' gM.2 oM1
      rw [e1] at this
      rw [← hn']
      exact properFlags_cut hT this i
  have cutRot : ∀ D : Diagram, GridBoundaryReturn D (0 * p) (p + w₀) p →
      HasPhysicalSquareCutBefore D (n' + 1) := by
    intro D g
    have := actual_vacant_grid_cut' g (occ0 D)
    rw [← hn']
    simpa using this
  have hGHr := (hgrid 0 (by omega)).2.2.2
  have hGFr := (hgrid 0 (by omega)).2.2.1
  -- the central constant
  have cF := fun j (hj : j < M) hv => vacant_central_window_const hη hq hC hC₂ hd hne hF rfl hM
    hspanF (by omega) hTF hN (fun j hj => (hgrid j hj).1) hj hv
  -- the middle constant and the central windows at the two ends
  set c : CohField := completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
    p w₀).detA with hcdef
  have hc : c ≠ 0 := fun h => SkewCoframeRigidity.CapRecognition.WeakCap.detA_ne_zero _
    (completeIntoCohField_injective' (h.trans (map_zero _).symm))
  have c0F : properWindowDet (cellProfile (η.compose C)).2 hTF (w₀ + 1) (n' + 1) = c := by
    have := cF 0 (by omega) (occ0 _)
    rw [headCutSeq_odd, show 2 * 0 + 2 = 2 * 1 from rfl, headCutSeq_even] at this
    rw [← hn']
    simpa using this
  have c1F : properWindowDet (cellProfile (η.compose C)).2 hTF ((M - 1) * (n' + 1) + w₀ + 1)
      (M * (n' + 1)) = c := by
    have := cF (M - 1) (by omega) (vacM1 _ hF hspanF)
    rw [headCutSeq_odd, show 2 * (M - 1) + 2 = 2 * M by omega, headCutSeq_even] at this
    rw [← hn']
    exact this
  have hcc : properWindowDet (cellProfile H).2 hTH (w₀ + 1) (n' + 1) *
      properWindowDet (cellProfile H).2 hTH ((M - 1) * (n' + 1) + w₀ + 1) (M * (n' + 1)) =
      c * c := by
    have e1 : headCutSeq p w₀ (2 * 0 + 1) = w₀ + 1 := by simp [headCutSeq]
    have e2 : headCutSeq p w₀ (2 * 0 + 2) = p := by simp [headCutSeq]
    have e3 : headCutSeq p w₀ (2 * (M - 1) + 1) = (M - 1) * p + w₀ + 1 := by
      rw [headCutSeq_odd]
    have e4 : headCutSeq p w₀ (2 * (M - 1) + 2) = M * p := by
      rw [show 2 * (M - 1) + 2 = 2 * M by omega, headCutSeq_even]
    have h := hendH
    rw [e1, e2, e3, e4] at h
    rw [← hn'] at *
    exact h
  have hN' : n + 1 = M * (n' + 1) + w₀ := by rw [← hn']; exact hN
  have hw' : w₀ < n' + 1 := by rw [← hn']; exact hw
  obtain ⟨hend, hendnz⟩ := end_heads_prod_eq hF hH hwhole.symm hTF hTH hspanF hspan hN' (by omega)
    hw' (cuts _ hTF hF hspanF (fun j hj => (hgrid j hj).1))
    (cuts _ hTH hH hspan (fun j hj => (hgrid j hj).2.1))
    (cutRot _ (hgrid 0 (by omega)).2.2.1 |> fun x => by simpa using x) (cutRot _ (hgrid 0 (by omega)).2.2.2 |> fun x => by simpa using x)
    (cutRot _ (by simpa using (hgrid 0 (by omega)).1.2)) (cutRot _ (by simpa using (hgrid 0 (by omega)).2.1.2))
    c hc c0F c1F _ _ rfl rfl hcc
  -- free head grids
  have heads := cells_free_head_grids_prod_eq_of_vac hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw
    hTH hTF hvacH
  have splitD : ∀ (D : Diagram) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      IsConnectedSkew D → span D = n + 1 →
      ∏ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta D) (j * p)
          (j * p + (p + w₀))) M, properWindowDet (cellProfile D).2 hT (j * p) (j * p + (w₀ + 1)) =
        properWindowDet (cellProfile D).2 hT 0 (w₀ + 1) *
          properWindowDet (cellProfile D).2 hT (M * (n' + 1)) (n + 1) *
          ∏ j ∈ (Finset.Icc 1 (M - 1)).filter (fun j =>
            ¬ PlacedPositiveComponent (chartBeta D) (j * p) (j * p + (p + w₀)) ∧
            ¬ PlacedPositiveComponent (chartBeta D) ((j - 1) * p) ((j - 1) * p + (p + w₀))),
            properWindowDet (cellProfile D).2 hT (j * p) (j * p + (w₀ + 1)) := by
    intro D hT hD hsD
    rw [prod_freeHeadGrids_split _ M hM (occ0 D) (vacM D hD hsD) (vacM1 D hD hsD)]
    have e0 : properWindowDet (cellProfile D).2 hT (0 * p) (0 * p + (w₀ + 1)) =
        properWindowDet (cellProfile D).2 hT 0 (w₀ + 1) := by simp
    have eM : properWindowDet (cellProfile D).2 hT (M * p) (M * p + (w₀ + 1)) =
        properWindowDet (cellProfile D).2 hT (M * (n' + 1)) (n + 1) := by
      rw [← hn']
      exact properWindowDet_top_eq _ hT _ _ _ (by omega) (le_refl _)
    rw [e0, eM]
  rw [splitD _ hTH hH hspan, splitD _ hTF hF hspanF, hend] at heads
  exact (mul_left_cancel₀ hendnz heads)


open scoped Classical in
/-- The determinant clause of the head-only budget, through central return. -/
theorem cells_head_budget_det {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 ≤ η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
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
  have hgrid : ∀ j, j < span C →
      GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) (η.width + 1) ∧
        GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) η.period.toNat := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨h1.2.1, h2.2.1⟩
  have hv : ∀ j, j < span C → ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
      (j * η.period.toNat + (η.period.toNat + η.width)) →
      properWindowDet (cellProfile H).2 hTH (headCutSeq η.period.toNat η.width (2 * j + 1))
        (headCutSeq η.period.toNat η.width (2 * j + 2)) =
      completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
        η.period.toNat η.width).detA := fun j hj hvj =>
    vacant_central_window_const hη hq hC hC₂ hd hne hH hwhole hM hspan (by omega) hTH hN hgrid hj hvj
  have occ0 : ¬ PlacedPositiveComponent (chartBeta H) (0 * η.period.toNat)
      (0 * η.period.toNat + (η.period.toNat + η.width)) := by
    intro h
    have := cellsStart_zero H η.period.toNat (η.period.toNat + η.width)
    rw [cellsStartIndicator_eq_ite, if_pos h] at this
    omega
  have occM1 : ¬ PlacedPositiveComponent (chartBeta H) ((span C - 1) * η.period.toNat)
      ((span C - 1) * η.period.toNat + (η.period.toNat + η.width)) := by
    intro h
    have h2 := placed_end_lt hH hspan h
    have : span C * η.period.toNat ≤ ((span C - 1) + 1) * η.period.toNat :=
      Nat.mul_le_mul_right _ (by omega)
    have e : ((span C - 1) + 1) * η.period.toNat = (span C - 1) * η.period.toNat + η.period.toNat := by
      ring
    omega
  exact cells_head_budget_det_of hη hq hC hC₂ hd hne hH hwhole hM hspan (by omega) hN hw hTH hTF
    (Finset.prod_eq_pow_card fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact hv j (Finset.mem_range.mp hj1) hj2)
    (by
      rw [hv 0 (by omega) occ0, hv (span C - 1) (by omega) occM1])
    a b hprodF

end SkewRestorationBash
