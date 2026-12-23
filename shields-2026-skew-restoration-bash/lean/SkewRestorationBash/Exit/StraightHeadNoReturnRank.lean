/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadNoReturn
import SkewRestorationBash.Exit.StraightHeadBudgetRank
import SkewRestorationBash.Exit.StraightHeadCentralRankIdentity
import SkewRestorationBash.Exit.StraightHeadBudgetFull

/-!
# The rank clause of the head-only budget without central return

The pair rank identity sums to `Σ_{j<M} rk Hj = M ν`; the occupied boards have rank `ν`; so the
vacant central ranks sum to `(M - r) ν`, and the first and last central ranks add to `2 ν`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

open scoped Classical in
theorem cells_head_budget_rank_noreturn {η : MarkedInner} (hη : η.IsLegal)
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
  set p := η.period.toNat with hpdef
  set w₀ := η.width with hwdef
  set M := span C with hMdef
  set ν : ℕ := (middleSlots (profileProperCap (cellProfile η.E).2) p w₀).card with hνdef
  have hgridH : ∀ j, j < M → GridBoundaryReturn H (j * p) (p + w₀) (w₀ + 1) ∧
      GridBoundaryReturn H (j * p) (p + w₀) p := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨h1.2.1, h2.2.1⟩
  have hfit : ∀ j (hj : j < M), j * p + (w₀ + 1) + (d + 1) ≤ n + 1 := by
    intro j hj
    have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right _ hj
    have h2 : (j + 1) * p = j * p + p := by ring
    omega
  have hex : ∀ j (hj : j < M), Nonempty (CentralReadingBoard hTH (hfit j hj)) := fun j hj =>
    cells_board_exists hη hq hC hC₂ hd hne hH hwhole (D := H) (Or.inr (Or.inr (Or.inl rfl))) hj hp
      hTH (hfit j hj)
  let bd : ∀ j (hj : j < M), CentralReadingBoard hTH (hfit j hj) := fun j hj => (hex j hj).some
  let rk : ℕ → ℕ := fun j => if h : j < M then (bd j h).board.rank else 0
  have hpairR : ∀ j, j < M → rk j + rk (M - 1 - j) = 2 * ν := by
    intro j hj
    have hm : M - 1 - j < M := by omega
    have := cells_central_rank_identity hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw hTH hTF hTHr
      hTFr hj (bd j hj) (bd (M - 1 - j) hm)
    simpa only [rk, dif_pos hj, dif_pos hm] using this
  have hsumAll : ∑ j ∈ Finset.range M, rk j = M * ν := by
    have hrefl : ∑ j ∈ Finset.range M, rk (M - 1 - j) = ∑ j ∈ Finset.range M, rk j :=
      Finset.sum_range_reflect rk M
    have h2 : ∑ j ∈ Finset.range M, (rk j + rk (M - 1 - j)) = M * (2 * ν) := by
      rw [Finset.sum_congr rfl fun j hj => hpairR j (Finset.mem_range.mp hj), Finset.sum_const,
        Finset.card_range]
      simp
    rw [Finset.sum_add_distrib, hrefl] at h2
    nlinarith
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
  have hocc : ∀ j, j < M →
      PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)) → rk j = ν := by
    intro j hj hP
    simp only [rk, dif_pos hj]
    exact (occupied_central_board_det hη hq hC hC₂ hd hH hwhole hspan hp hTH hP (bd j hj)).2
  have hvac : ∀ j, j < M → ¬ PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)) →
      properWindowRank (cellProfile H).2 hTH (headCutSeq p w₀ (2 * j + 1))
        (headCutSeq p w₀ (2 * j + 2)) = rk j := by
    intro j hj hv
    simp only [rk, dif_pos hj]
    have h1 : headCutSeq p w₀ (2 * j + 1) = j * p + (w₀ + 1) := by
      rw [headCutSeq_odd]; ring
    have h2 : headCutSeq p w₀ (2 * j + 2) = j * p + (w₀ + 1) + (d + 1) := by
      rw [show 2 * j + 2 = 2 * (j + 1) by ring, headCutSeq_even]
      have : (j + 1) * p = j * p + p := by ring
      omega
    rw [h1, h2]
    exact central_window_rank_eq_board (bd j hj)
  have rH : ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
      (j * p) (j * p + (p + w₀)))).card = (SkewRibbonPeriod.interior C).card :=
    occupied_slots_card hη hq hC hC₂ hd hne hH hwhole (hspan.trans hN)
  have hsplit : ∑ j ∈ (Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
      (j * p) (j * p + (p + w₀))), rk j +
      ∑ j ∈ (Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀))), rk j = ∑ j ∈ Finset.range M, rk j := by
    convert Finset.sum_filter_add_sum_filter_not (Finset.range M)
      (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀))) rk
  have hoccsum : ∑ j ∈ (Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
      (j * p) (j * p + (p + w₀))), rk j =
      ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀)))).card * ν := by
    rw [Finset.sum_eq_card_nsmul (b := ν) fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact hocc j (Finset.mem_range.mp hj1) hj2]
    simp
  have cH' := Finset.card_filter_add_card_filter_not (s := Finset.range M)
    (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)))
  rw [Finset.card_range] at cH'
  have hvacsum : ∑ j ∈ (Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
      (j * p) (j * p + (p + w₀))), rk j =
      ((Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀)))).card * ν := by
    rw [hoccsum, hsumAll] at hsplit
    have : M * ν = ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + w₀)))).card * ν + ((Finset.range M).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + w₀)))).card * ν := by
      rw [← add_mul, cH']
    linarith
  refine cells_head_budget_rank_of hη hq hC hC₂ hd hne hH hwhole hM hspan (by omega) hN hw hTH hTF ?_ ?_
    ra rb hprod
  · rw [← hvacsum]
    exact Finset.sum_congr rfl fun j hj => by
      obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
      exact hvac j (Finset.mem_range.mp hj1) hj2
  · have h0 := hvac 0 (by omega) occ0
    have h1 := hvac (M - 1) (by omega) occM1
    have hid := hpairR 0 (by omega)
    rw [h0, h1]
    have e : M - 1 - 0 = M - 1 := rfl
    rw [e] at hid
    exact hid.trans (two_mul ν)

open scoped Classical in
/-- The head-only budget (determinant and rank clauses) of the pure-cell mate, with no hypothesis on
the mate's individual central boards. -/
theorem cells_head_budget_noreturn {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTFr : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ∃ (A B : CohField) (ρA ρB : ℕ),
      (∀ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j => coarseX C j = 1 ∧ coarseY C j = 1),
        properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = A ∧
        (properWindowRows (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))).card = ρA) ∧
      (∀ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j => coarseX C j = 0 ∧ coarseY C j = 0),
        properWindowDet (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1)) = B ∧
        (properWindowRows (cellProfile (η.compose C)).2 hTF (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))).card = ρB) ∧
      (∏ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        properWindowDet (cellProfile H).2 hTH (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))) =
        A ^ ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card *
          B ^ ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card ∧
      (∑ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        (properWindowRows (cellProfile H).2 hTH (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))).card) =
        ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card * ρA +
          ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card * ρB := by
  have hF : IsConnectedSkew (η.compose C) := hη.isConnectedSkew_compose hC
  have hgridF : ∀ j, j < span C →
      GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          (η.width + 1) ∧
        GridBoundaryReturn (η.compose C) (j * η.period.toNat) (η.period.toNat + η.width)
          η.period.toNat := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨h1.1.1, h2.1.1⟩
  obtain ⟨A, B, ρA, ρB, hprod, hrank, h11, h00⟩ := free_heads_source_eval hη hq hC hC₂ hd hne hN
    hw hTF hgridF
  exact ⟨A, B, ρA, ρB, h11, h00,
    cells_head_budget_det_noreturn hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw hTH hTF hTHr
      hTFr A B hprod,
    cells_head_budget_rank_noreturn hη hq hC hC₂ hd hne hH hwhole hM hspan hp hN hw hTH hTF hTHr
      hTFr ρA ρB hrank⟩

end SkewRestorationBash
