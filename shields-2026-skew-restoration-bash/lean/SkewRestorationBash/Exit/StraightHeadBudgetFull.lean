/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.StraightHeadBudgetRank

/-!
# The head-only budget of the pure-cell mate

`a27geometry:head-budget`, head-only clause, for the cells exit: the interior free heads `T_α` of
the mate satisfy `∏ det T_α = A ^ u * B ^ (e - u)` and `Σ ρ(T_α) = u ρ(N_1) + (e - u) ρ(N_0)`, where
`N_1`, `N_0` are the source's head windows at the grids with coarse bits `(1,1)` and `(0,0)`, `u`
counts the first kind and `e - u` the second.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

open scoped Classical in
theorem cells_head_budget {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hM : 2 ≤ span C) (hspan : span H = n + 1)
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (hN : n + 1 = span C * η.period.toNat + η.width) (hw : η.width < η.period.toNat)
    (hTH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hTF : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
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
    cells_head_budget_det hη hq hC hC₂ hd hne hH hwhole hM hspan (by omega) hN hw hTH hTF A B hprod,
    cells_head_budget_rank hη hq hC hC₂ hd hne hH hwhole hM hspan (by omega) hN hw hTH hTF ρA ρB hrank⟩

end SkewRestorationBash
