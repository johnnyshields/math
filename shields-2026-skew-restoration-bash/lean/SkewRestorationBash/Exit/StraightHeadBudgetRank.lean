/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBudget
import SkewRestorationBash.Exit.StraightHeadRankConst
import SkewRestorationBash.Exit.StraightHeadEndRank

/-!
# The head-only budget of the pure-cell mate (rank clause)

The row counts of the interior free heads of the mate sum to `u * ra + z * rb`, where `ra`, `rb`
are the ranks of the head windows at grids with coarse bits `(1,1)` and `(0,0)`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

open scoped Classical in
theorem slotRank_head (G : Diagram) {r n : ℕ} (P : Profile r) (hT : P.xi 0 = ((n + 1 : ℕ) : ℤ))
    (p w₀ j : ℕ) (hj : ¬ PlacedPositiveComponent (chartBeta G) (j * p) (j * p + (p + w₀))) :
    slotRank G P hT p w₀ (2 * j) = properWindowRank P hT (j * p) (j * p + (w₀ + 1)) := by
  unfold slotRank
  rw [slotNext_vacant _ j hj, headCutSeq_even, headCutSeq_odd]
  congr 1

theorem sum_freeHeadGrids_split_nat (occ : ℕ → Prop) [DecidablePred occ]
    (M : ℕ) (hM : 2 ≤ M) (h0 : ¬ occ 0) (hM0 : ¬ occ M) (hM1 : ¬ occ (M - 1)) (g : ℕ → ℕ) :
    ∑ j ∈ freeHeadGrids occ M, g j =
      g 0 + g M + ∑ j ∈ (Finset.Icc 1 (M - 1)).filter (fun j => ¬ occ j ∧ ¬ occ (j - 1)), g j := by
  have := prod_freeHeadGrids_split (K := Multiplicative ℕ) occ M hM h0 hM0 hM1
    (fun j => Multiplicative.ofAdd (g j))
  have h := congrArg Multiplicative.toAdd this
  simpa [toAdd_prod, toAdd_mul] using h

theorem vacant_central_window_rank_const {η : MarkedInner} (hη : η.IsLegal)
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
    properWindowRank (cellProfile D).2 hT (headCutSeq η.period.toNat η.width (2 * j + 1))
      (headCutSeq η.period.toNat η.width (2 * j + 2)) =
      (middleSlots (profileProperCap (cellProfile η.E).2) η.period.toNat η.width).card := by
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
    rw [e1, e2, middle_slots_nogap _ p w₀ hpe]
    exact properWindowRank_empty _ _ (fun i h => by omega)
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
  exact central_window_rank_const hη hq hC hC₂ hd hne hD hwhole hM hspan hdd hT hj hA
    (window_balanced_of_cuts cut1 cut2)

open scoped Classical in
theorem cells_head_budget_rank_of {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 ≤ η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hvacR : ∑ j ∈ (Finset.range (span C)).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width))),
      properWindowRank (cellProfile H).2 hTH (headCutSeq η.period.toNat η.width (2 * j + 1))
        (headCutSeq η.period.toNat η.width (2 * j + 2)) =
      ((Finset.range (span C)).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width)))).card *
      (middleSlots (profileProperCap (cellProfile η.E).2) η.period.toNat η.width).card)
    (hendR : properWindowRank (cellProfile H).2 hTH
        (headCutSeq η.period.toNat η.width (2 * 0 + 1))
        (headCutSeq η.period.toNat η.width (2 * 0 + 2)) +
      properWindowRank (cellProfile H).2 hTH
        (headCutSeq η.period.toNat η.width (2 * (span C - 1) + 1))
        (headCutSeq η.period.toNat η.width (2 * (span C - 1) + 2)) =
      (middleSlots (profileProperCap (cellProfile η.E).2) η.period.toNat η.width).card +
      (middleSlots (profileProperCap (cellProfile η.E).2) η.period.toNat η.width).card)
    (ra rb : ℕ)
    (hprod : ∑ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        (properWindowRows (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))).card =
        ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card * ra +
          ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card * rb) :
      ∑ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        (properWindowRows (cellProfile H).2 hTH (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))).card =
        ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card * ra +
          ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card * rb := by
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
  rw [← hprod]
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
  -- ranks of the child and central windows
  set ρc : ℕ := (cellProfile η.E).1 + 1 with hρc
  set crk : ℕ := (middleSlots (profileProperCap (cellProfile η.E).2) p w₀).card with hcrk
  have rkChild : ∀ (D : Diagram) (hD : IsConnectedSkew D), cellSchur D = cellSchur (η.compose C) →
      ∀ (hs : span D = n + 1) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (j : ℕ),
      PlacedPositiveComponent (chartBeta D) (j * p) (j * p + (p + w₀)) →
      properWindowRank (cellProfile D).2 hT (j * p) ((j + 1) * p + w₀ + 1) = ρc := by
    intro D hD hw' hs hT j hP
    have := placed_child_window_rank_const hη hC hC₂ hd hD hw' hs hT hP
    unfold properWindowRank
    rw [show (j + 1) * p + w₀ + 1 = j * p + (p + w₀ + 1) by ring]
    exact this
  have sH := rank_proper_split hH hTH hN hw ρc (fun j _ hP => rkChild H hH hwhole hspan hTH j hP)
  have sF := rank_proper_split hF hTF hN hw ρc
    (fun j _ hP => rkChild _ hF rfl hspanF hTF j hP)
  have vH := hvacR
  have vF : ∑ j ∈ (Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta (η.compose C))
        (j * p) (j * p + (p + w₀))),
      properWindowRank (cellProfile (η.compose C)).2 hTF (headCutSeq p w₀ (2 * j + 1))
        (headCutSeq p w₀ (2 * j + 2)) =
      ((Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta (η.compose C))
        (j * p) (j * p + (p + w₀)))).card * crk := by
    rw [Finset.sum_eq_card_nsmul (b := crk)]
    · simp
    · intro j hj
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact vacant_central_window_rank_const hη hq hC hC₂ hd hne hF rfl hM hspanF hp hTF hN
        (fun j hj => (hgrid j hj).1) (Finset.mem_range.mp hj1) hj2
  have rH : ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
      (j * p) (j * p + (p + w₀)))).card = (SkewRibbonPeriod.interior C).card :=
    occupied_slots_card hη hq hC hC₂ hd hne hH hwhole (hspan.trans hN)
  have rF : ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta (η.compose C))
      (j * p) (j * p + (p + w₀)))).card = (SkewRibbonPeriod.interior C).card :=
    occupied_slots_card hη hq hC hC₂ hd hne hF rfl (hspanF.trans hN)
  have cH' := Finset.card_filter_add_card_filter_not (s := Finset.range M)
    (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)))
  have cF' := Finset.card_filter_add_card_filter_not (s := Finset.range M)
    (fun j => PlacedPositiveComponent (chartBeta (η.compose C)) (j * p) (j * p + (p + w₀)))
  rw [Finset.card_range] at cH' cF'
  have htotal : (cellProfile H).1 = (cellProfile (η.compose C)).1 :=
    (properCap_detA_eq_of_cellSchur_eq hH hF hwhole).1
  rw [vH] at sH
  rw [vF] at sF
  have hvac : ((Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀)))).card =
      ((Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta (η.compose C))
        (j * p) (j * p + (p + w₀)))).card := by omega
  rw [rH] at sH
  rw [rF] at sF
  rw [hvac] at sH
  -- the head sums
  have hsumH := prod_heads_eq_grids (K := Multiplicative ℕ)
    (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))) M
    (fun s => Multiplicative.ofAdd (slotRank H (cellProfile H).2 hTH p w₀ s))
  have hsumF := prod_heads_eq_grids (K := Multiplicative ℕ)
    (fun j => PlacedPositiveComponent (chartBeta (η.compose C)) (j * p) (j * p + (p + w₀))) M
    (fun s => Multiplicative.ofAdd (slotRank (η.compose C) (cellProfile (η.compose C)).2 hTF p w₀ s))
  have hsumH' := congrArg Multiplicative.toAdd hsumH
  have hsumF' := congrArg Multiplicative.toAdd hsumF
  simp only [toAdd_prod, toAdd_ofAdd] at hsumH' hsumF'
  have gridH : ∑ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
        (j * p + (p + w₀))) M, slotRank H (cellProfile H).2 hTH p w₀ (2 * j) =
      ∑ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
        (j * p + (p + w₀))) M, properWindowRank (cellProfile H).2 hTH (j * p)
          (j * p + (w₀ + 1)) :=
    Finset.sum_congr rfl fun j hj =>
      slotRank_head H _ hTH p w₀ j (Finset.mem_filter.mp hj).2.1
  have gridF : ∑ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta (η.compose C))
        (j * p) (j * p + (p + w₀))) M, slotRank (η.compose C) (cellProfile (η.compose C)).2 hTF p
          w₀ (2 * j) =
      ∑ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta (η.compose C)) (j * p)
        (j * p + (p + w₀))) M, properWindowRank (cellProfile (η.compose C)).2 hTF (j * p)
          (j * p + (w₀ + 1)) :=
    Finset.sum_congr rfl fun j hj =>
      slotRank_head _ _ hTF p w₀ j (Finset.mem_filter.mp hj).2.1
  have hheads : ∑ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta H) (j * p)
        (j * p + (p + w₀))) M, properWindowRank (cellProfile H).2 hTH (j * p) (j * p + (w₀ + 1)) =
      ∑ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta (η.compose C))
        (j * p) (j * p + (p + w₀))) M, properWindowRank (cellProfile (η.compose C)).2 hTF (j * p)
          (j * p + (w₀ + 1)) := by
    rw [← gridH, ← gridF, ← hsumH', ← hsumF']
    omega
  have c0F : properWindowRank (cellProfile (η.compose C)).2 hTF (w₀ + 1) (n' + 1) = crk := by
    have := vacant_central_window_rank_const hη hq hC hC₂ hd hne hF rfl hM hspanF hp hTF hN
      (fun j hj => (hgrid j hj).1) (by omega : 0 < M) (occ0 _)
    rw [headCutSeq_odd, show 2 * 0 + 2 = 2 * 1 from rfl, headCutSeq_even] at this
    rw [← hn']
    simpa using this
  have c1F : properWindowRank (cellProfile (η.compose C)).2 hTF ((M - 1) * (n' + 1) + w₀ + 1)
      (M * (n' + 1)) = crk := by
    have := vacant_central_window_rank_const hη hq hC hC₂ hd hne hF rfl hM hspanF hp hTF hN
      (fun j hj => (hgrid j hj).1) (by omega : M - 1 < M) (vacM1 _ hF hspanF)
    rw [headCutSeq_odd, show 2 * (M - 1) + 2 = 2 * M by omega, headCutSeq_even] at this
    rw [← hn']
    exact this
  have hxx : properWindowRank (cellProfile H).2 hTH (w₀ + 1) (n' + 1) +
      properWindowRank (cellProfile H).2 hTH ((M - 1) * (n' + 1) + w₀ + 1) (M * (n' + 1)) =
      crk + crk := by
    have e1 : headCutSeq p w₀ (2 * 0 + 1) = w₀ + 1 := by simp [headCutSeq]
    have e2 : headCutSeq p w₀ (2 * 0 + 2) = p := by simp [headCutSeq]
    have e3 : headCutSeq p w₀ (2 * (M - 1) + 1) = (M - 1) * p + w₀ + 1 := by
      rw [headCutSeq_odd]
    have e4 : headCutSeq p w₀ (2 * (M - 1) + 2) = M * p := by
      rw [show 2 * (M - 1) + 2 = 2 * M by omega, headCutSeq_even]
    have h := hendR
    rw [e1, e2, e3, e4] at h
    rw [← hn'] at *
    exact h
  have hN' : n + 1 = M * (n' + 1) + w₀ := by rw [← hn']; exact hN
  have hw' : w₀ < n' + 1 := by rw [← hn']; exact hw
  have hend := end_heads_rank_eq hF hH hwhole.symm hTF hTH hspanF hspan hN' (by omega) hw'
    (cutRot _ (hgrid 0 (by omega)).2.2.1 |> fun x => by simpa using x)
    (cutRot _ (hgrid 0 (by omega)).2.2.2 |> fun x => by simpa using x)
    (cutRot _ (by simpa using (hgrid 0 (by omega)).1.2))
    (cutRot _ (by simpa using (hgrid 0 (by omega)).2.1.2)) crk crk c0F c1F _ _ rfl rfl hxx
  have splitD : ∀ (D : Diagram) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)),
      IsConnectedSkew D → span D = n + 1 →
      ∑ j ∈ freeHeadGrids (fun j => PlacedPositiveComponent (chartBeta D) (j * p)
          (j * p + (p + w₀))) M, properWindowRank (cellProfile D).2 hT (j * p) (j * p + (w₀ + 1)) =
        properWindowRank (cellProfile D).2 hT 0 (w₀ + 1) +
          properWindowRank (cellProfile D).2 hT (M * (n' + 1)) (n + 1) +
          ∑ j ∈ (Finset.Icc 1 (M - 1)).filter (fun j =>
            ¬ PlacedPositiveComponent (chartBeta D) (j * p) (j * p + (p + w₀)) ∧
            ¬ PlacedPositiveComponent (chartBeta D) ((j - 1) * p) ((j - 1) * p + (p + w₀))),
            properWindowRank (cellProfile D).2 hT (j * p) (j * p + (w₀ + 1)) := by
    intro D hT hD hsD
    rw [sum_freeHeadGrids_split_nat _ M hM (occ0 D) (vacM D hD hsD) (vacM1 D hD hsD)]
    have e0 : properWindowRank (cellProfile D).2 hT (0 * p) (0 * p + (w₀ + 1)) =
        properWindowRank (cellProfile D).2 hT 0 (w₀ + 1) := by simp
    have eM : properWindowRank (cellProfile D).2 hT (M * p) (M * p + (w₀ + 1)) =
        properWindowRank (cellProfile D).2 hT (M * (n' + 1)) (n + 1) := by
      rw [← hn']
      exact properWindowRank_top_eq _ hT _ _ _ (by omega) (le_refl _)
    rw [e0, eM]
  rw [splitD _ hTH hH hspan, splitD _ hTF hF hspanF] at hheads
  simp only [properWindowRank] at hheads hend
  omega


open scoped Classical in
/-- The rank clause of the head-only budget, through central return. -/
theorem cells_head_budget_rank {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 ≤ η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (ra rb : ℕ)
    (hprod : ∑ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta (η.compose C)) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta (η.compose C)) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        (properWindowRows (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))).card =
        ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card * ra +
          ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card * rb) :
      ∑ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        (properWindowRows (cellProfile H).2 hTH (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))).card =
        ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card * ra +
          ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card * rb := by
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
      properWindowRank (cellProfile H).2 hTH (headCutSeq η.period.toNat η.width (2 * j + 1))
        (headCutSeq η.period.toNat η.width (2 * j + 2)) =
      (middleSlots (profileProperCap (cellProfile η.E).2) η.period.toNat η.width).card :=
    fun j hj hvj => vacant_central_window_rank_const hη hq hC hC₂ hd hne hH hwhole hM hspan (by omega) hTH
      hN hgrid hj hvj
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
  exact cells_head_budget_rank_of hη hq hC hC₂ hd hne hH hwhole hM hspan (by omega) hN hw hTH hTF
    (by
      rw [Finset.sum_eq_card_nsmul (b := (middleSlots (profileProperCap (cellProfile η.E).2)
        η.period.toNat η.width).card) (fun j hj => by
          obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
          exact hv j (Finset.mem_range.mp hj1) hj2)]
      simp)
    (by rw [hv 0 (by omega) occ0, hv (span C - 1) (by omega) occM1])
    ra rb hprod

end SkewRestorationBash
