/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBudgetFull

/-!
# `a27geometry:combined-det` and `a27geometry:combined-rank` for the pure-cell mate

The interior free heads `T_α` and the `M - r - 2` vacant central windows `B_β` (all vacant slots
except the first and the last, which lie in the exterior caps) satisfy
`∏ det T_α ∏ det B_β = A^u B^(e-u) (det 𝒞)^(M-r-2)` and the corresponding rank sum, through
central return.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

open scoped Classical in
/-- The vacant interior slots `1 ≤ j ≤ M - 2` number `M - r - 2`. -/
theorem vacant_interior_card {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose C)) {n : ℕ} (hM : 2 ≤ span C)
    (hspan : span H = n + 1) (hN : n + 1 = span C * η.period.toNat + η.width) :
    ((Finset.Icc 1 (span C - 2)).filter (fun j =>
        ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
          (j * η.period.toNat + (η.period.toNat + η.width)))).card =
      span C - (SkewRibbonPeriod.interior C).card - 2 := by
  set p := η.period.toNat with hp
  set M := span C with hMdef
  have rH : ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
      (j * p) (j * p + (p + η.width)))).card = (SkewRibbonPeriod.interior C).card :=
    occupied_slots_card hη hq hC hC₂ hd hne hH hwhole (hspan.trans hN)
  have cH := Finset.card_filter_add_card_filter_not (s := Finset.range M)
    (fun j => PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + η.width)))
  rw [Finset.card_range] at cH
  have occ_lt : ∀ j, PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + η.width)) →
      j + 1 < M := by
    intro j hj
    have h := placed_end_lt hH hspan hj
    by_contra hge
    have : M * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (by omega)
    have e : (j + 1) * p = j * p + p := by ring
    omega
  have o0 : ¬ PlacedPositiveComponent (chartBeta H) (0 * p) (0 * p + (p + η.width)) := by
    intro h
    have := cellsStart_zero H p (p + η.width)
    rw [cellsStartIndicator_eq_ite, if_pos h] at this
    omega
  have hset : (Finset.range M).filter (fun j => ¬ PlacedPositiveComponent (chartBeta H)
        (j * p) (j * p + (p + η.width))) =
      insert 0 (insert (M - 1) ((Finset.Icc 1 (M - 2)).filter (fun j =>
        ¬ PlacedPositiveComponent (chartBeta H) (j * p) (j * p + (p + η.width))))) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨hj, hv⟩
      by_cases h0 : j = 0
      · exact Or.inl h0
      · by_cases h1 : j = M - 1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨⟨by omega, by omega⟩, hv⟩)
    · rintro (rfl | rfl | ⟨⟨h1, h2⟩, hv⟩)
      · exact ⟨by omega, o0⟩
      · exact ⟨by omega, fun h => by have := occ_lt _ h; omega⟩
      · exact ⟨by omega, hv⟩
  have hcard := congrArg Finset.card hset
  rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]; omega),
    Finset.card_insert_of_notMem (by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega)] at hcard
  omega

open scoped Classical in
/-- `a27geometry:combined-det` and `a27geometry:combined-rank` for the pure-cell mate, via central
return.  `c = det 𝒞` and `ν = rk 𝒞` are the determinant and the rank of the middle of the native
inner; the central boards `B_β` are the vacant windows `1 ≤ j ≤ M - 2`. -/
theorem cells_combined_budget {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    ∃ (A B : CohField) (ρA ρB : ℕ),
      (∏ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        properWindowDet (cellProfile H).2 hTH (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))) *
      (∏ j ∈ (Finset.Icc 1 (span C - 2)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width))),
        properWindowDet (cellProfile H).2 hTH (headCutSeq η.period.toNat η.width (2 * j + 1))
          (headCutSeq η.period.toNat η.width (2 * j + 2))) =
        A ^ ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card *
          B ^ ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card *
          (completeIntoCohField (middleWeakCap (profileProperCap (cellProfile η.E).2)
            η.period.toNat η.width).detA) ^ (span C - (SkewRibbonPeriod.interior C).card - 2) ∧
      (∑ j ∈ (Finset.Icc 1 (span C - 1)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width)) ∧
          ¬ PlacedPositiveComponent (chartBeta H) ((j - 1) * η.period.toNat)
            ((j - 1) * η.period.toNat + (η.period.toNat + η.width))),
        properWindowRank (cellProfile H).2 hTH (j * η.period.toNat)
          (j * η.period.toNat + (η.width + 1))) +
      (∑ j ∈ (Finset.Icc 1 (span C - 2)).filter (fun j =>
          ¬ PlacedPositiveComponent (chartBeta H) (j * η.period.toNat)
            (j * η.period.toNat + (η.period.toNat + η.width))),
        properWindowRank (cellProfile H).2 hTH (headCutSeq η.period.toNat η.width (2 * j + 1))
          (headCutSeq η.period.toNat η.width (2 * j + 2))) =
        ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 1 ∧ coarseY C j = 1)).card * ρA +
          ((Finset.Icc 1 (span C - 1)).filter
            (fun j => coarseX C j = 0 ∧ coarseY C j = 0)).card * ρB +
          (span C - (SkewRibbonPeriod.interior C).card - 2) *
            (middleSlots (profileProperCap (cellProfile η.E).2) η.period.toNat η.width).card := by
  obtain ⟨A, B, ρA, ρB, -, -, hdet, hrank⟩ := cells_head_budget hη hq hC hC₂ hd hne hH hwhole hM
    hspan hp hN hw hTH hTF
  have hgrid : ∀ j, j < span C →
      GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) (η.width + 1) ∧
        GridBoundaryReturn H (j * η.period.toNat) (η.period.toNat + η.width) η.period.toNat := by
    intro j hj
    have h1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inl rfl)
    have h2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole.symm hj
      (Or.inr rfl)
    exact ⟨h1.2.1, h2.2.1⟩
  have hcard := vacant_interior_card hη hq hC hC₂ hd hne hH hwhole hM hspan hN
  refine ⟨A, B, ρA, ρB, ?_, ?_⟩
  · rw [hdet, Finset.prod_eq_pow_card (b := completeIntoCohField (middleWeakCap
      (profileProperCap (cellProfile η.E).2) η.period.toNat η.width).detA) (fun j hj => by
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
        have hjr := Finset.mem_Icc.mp hj1
        exact vacant_central_window_const hη hq hC hC₂ hd hne hH hwhole hM hspan (by omega) hTH hN
          hgrid (by omega) hj2), hcard]
  · unfold properWindowRank at *
    rw [hrank, Finset.sum_eq_card_nsmul (b := (middleSlots (profileProperCap (cellProfile η.E).2)
      η.period.toNat η.width).card) (fun j hj => by
        obtain ⟨hj1, hj2⟩ := Finset.mem_filter.mp hj
        have hjr := Finset.mem_Icc.mp hj1
        exact vacant_central_window_rank_const hη hq hC hC₂ hd hne hH hwhole hM hspan (by omega) hTH hN
          hgrid (by omega) hj2), hcard]
    simp [smul_eq_mul]

end SkewRestorationBash
