/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFreeCuts
import SkewRestorationBash.CentralOriginalGrid

/-!
# A grid free in the source pair is free in all four reads

The paper: ``Suppose the current target at grid \(j\) is bad, hence double free in both actual and
source.''  The source pair is the composite `η.compose C` and its half-turn.  If no full child of the
source starts at the grids `g - 1` and `g`, in either direction, then by the original mirror count
`a27position:mirror-count` (the starts of the mate and its half-turn at an absolute offset are as
many as those of the source and its half-turn) no child of the mate starts there either.  The
boundary returns at both slots hold for all four reads by
`original_pure_cell_all_grid_boundaries`.  So the four reads are `FreeAt` the grid.
-/

namespace SkewRestorationBash

open SkewGluing SkewRibbonPeriod
open SkewAreaInduction (HasDiscreteInterior)

/-- The boundary returns of the four reads at both slots of a grid, and the original mirror count at
both slots, in terms of the indicators of full children. -/
theorem four_free_aux {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    {g : ℕ} (hg : 1 ≤ g) (hgM : g < span C) :
    let p := η.period.toNat
    let S := η.period.toNat + η.width
    ((GridBoundaryReturn (η.compose C) ((g - 1) * p) S p ∧
        GridBoundaryReturn (rotate (η.compose C)) ((g - 1) * p) S p) ∧
      GridBoundaryReturn H ((g - 1) * p) S p ∧ GridBoundaryReturn (rotate H) ((g - 1) * p) S p) ∧
    ((GridBoundaryReturn (η.compose C) ((g - 1) * p + p) S (η.width + 1) ∧
        GridBoundaryReturn (rotate (η.compose C)) ((g - 1) * p + p) S (η.width + 1)) ∧
      GridBoundaryReturn H ((g - 1) * p + p) S (η.width + 1) ∧
        GridBoundaryReturn (rotate H) ((g - 1) * p + p) S (η.width + 1)) ∧
    (∀ a, a = (g - 1) * p ∨ a = (g - 1) * p + p →
      cellStart (chartBeta H) S a + cellStart (chartBeta (rotate H)) S a =
        cellStart (chartBeta (η.compose C)) S a + cellStart (chartBeta (rotate (η.compose C))) S a) := by
  classical
  have hFc := hη.isConnectedSkew_compose hC
  have hpcast : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hp : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hFSpan : span (η.compose C) = span C * η.period.toNat + η.width := by
    have h := MarkedInner.span_compose hC hη
    rw [← hpcast] at h
    exact_mod_cast h
  have e : (g - 1) * η.period.toNat + η.period.toNat = g * η.period.toNat := by
    obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
    simp [Nat.succ_mul]
  have hb1 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole
    (j := g - 1) (l := η.period.toNat) (by omega) (Or.inr rfl)
  have hb2 := original_pure_cell_all_grid_boundaries hη hq hC hC₂ hd hne hH hwhole
    (j := g) (l := η.width + 1) hgM (Or.inl rfl)
  simp only at hb1 hb2 ⊢
  rw [← e] at hb2
  have hq1 : (g - 1) * η.period.toNat < span (η.compose C) := by
    have : g * η.period.toNat ≤ span C * η.period.toNat := Nat.mul_le_mul_right _ hgM.le
    rw [hFSpan]; omega
  have hq2 : (g - 1) * η.period.toNat + η.period.toNat < span (η.compose C) := by
    have := Nat.mul_lt_mul_of_pos_right hgM hp
    rw [e, hFSpan]; omega
  have m1 := original_pure_cell_mirror_count hη hC hC₂ hd hFc hH rfl hwhole hq1
  have m2 := original_pure_cell_mirror_count hη hC hC₂ hd hFc hH rfl hwhole hq2
  simp only at m1 m2
  exact ⟨⟨⟨hb1.1.1, hb1.1.2⟩, hb1.2.1, hb1.2.2⟩, ⟨⟨hb2.1.1, hb2.1.2⟩, hb2.2.1, hb2.2.2⟩,
    fun a ha => by rcases ha with rfl | rfl; exacts [m1, m2]⟩

private theorem cellStart_zero_of_not (D : Diagram) (S a : ℕ)
    (h : ¬ PlacedPositiveComponent (chartBeta D) a (a + S)) : cellStart (chartBeta D) S a = 0 := by
  classical
  unfold cellStart; simp [h]

private theorem not_of_cellStart_zero (D : Diagram) (S a : ℕ)
    (h : cellStart (chartBeta D) S a = 0) : ¬ PlacedPositiveComponent (chartBeta D) a (a + S) := by
  classical
  intro hP; unfold cellStart at h; simp [hP] at h

/-- **The four reads are free at a grid free in the source pair.** -/
theorem four_free_of_source_free {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    {g : ℕ} (hg : 1 ≤ g) (hgM : g < span C)
    (hF : IsFreeGridHead (η.compose C) ((g - 1) * η.period.toNat) η.period.toNat
      (η.period.toNat + η.width))
    (hFr : IsFreeGridHead (rotate (η.compose C)) ((g - 1) * η.period.toNat) η.period.toNat
      (η.period.toNat + η.width)) :
    FreeAt (η.compose C) η.period.toNat η.width g ∧
      FreeAt (rotate (η.compose C)) η.period.toNat η.width g ∧
      FreeAt H η.period.toNat η.width g ∧ FreeAt (rotate H) η.period.toNat η.width g := by
  obtain ⟨⟨⟨b1F, b1Fr⟩, b1H, b1Hr⟩, ⟨⟨b2F, b2Fr⟩, b2H, b2Hr⟩, m⟩ :=
    four_free_aux hη hq hC hC₂ hd hne hH hwhole hg hgM
  have m1 := m _ (Or.inl rfl)
  have m2 := m _ (Or.inr rfl)
  have s1 := cellStart_zero_of_not _ _ _ hF.1
  have s1' := cellStart_zero_of_not _ _ _ hFr.1
  have s2 := cellStart_zero_of_not _ _ _ hF.2
  have s2' := cellStart_zero_of_not _ _ _ hFr.2
  have fH1 := not_of_cellStart_zero H (η.period.toNat + η.width) ((g - 1) * η.period.toNat) (by omega)
  have fHr1 := not_of_cellStart_zero (rotate H) (η.period.toNat + η.width) ((g - 1) * η.period.toNat) (by omega)
  have fH2 := not_of_cellStart_zero H (η.period.toNat + η.width) ((g - 1) * η.period.toNat + η.period.toNat) (by omega)
  have fHr2 := not_of_cellStart_zero (rotate H) (η.period.toNat + η.width) ((g - 1) * η.period.toNat + η.period.toNat)
    (by omega)
  exact ⟨⟨hF, b1F, b2F⟩, ⟨hFr, b1Fr, b2Fr⟩, ⟨⟨fH1, fH2⟩, b1H, b2H⟩, ⟨⟨fHr1, fHr2⟩, b1Hr, b2Hr⟩⟩

/-- **The four reads are free at a grid free in the mate and its half-turn.**  The converse of
`four_free_of_source_free`: the mirror count is an equality, so a grid with no start in either actual
direction has none in the source pair either. -/
theorem four_free_of_actual_free {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (η.compose C) = cellSchur H)
    {g : ℕ} (hg : 1 ≤ g) (hgM : g < span C)
    (hHf : IsFreeGridHead H ((g - 1) * η.period.toNat) η.period.toNat
      (η.period.toNat + η.width))
    (hHr : IsFreeGridHead (rotate H) ((g - 1) * η.period.toNat) η.period.toNat
      (η.period.toNat + η.width)) :
    FreeAt (η.compose C) η.period.toNat η.width g ∧
      FreeAt (rotate (η.compose C)) η.period.toNat η.width g ∧
      FreeAt H η.period.toNat η.width g ∧ FreeAt (rotate H) η.period.toNat η.width g := by
  obtain ⟨⟨⟨b1F, b1Fr⟩, b1H, b1Hr⟩, ⟨⟨b2F, b2Fr⟩, b2H, b2Hr⟩, m⟩ :=
    four_free_aux hη hq hC hC₂ hd hne hH hwhole hg hgM
  have m1 := m _ (Or.inl rfl)
  have m2 := m _ (Or.inr rfl)
  have s1 := cellStart_zero_of_not _ _ _ hHf.1
  have s1' := cellStart_zero_of_not _ _ _ hHr.1
  have s2 := cellStart_zero_of_not _ _ _ hHf.2
  have s2' := cellStart_zero_of_not _ _ _ hHr.2
  have fF1 := not_of_cellStart_zero (η.compose C) (η.period.toNat + η.width) ((g - 1) * η.period.toNat) (by omega)
  have fFr1 := not_of_cellStart_zero (rotate (η.compose C)) (η.period.toNat + η.width) ((g - 1) * η.period.toNat) (by omega)
  have fF2 := not_of_cellStart_zero (η.compose C) (η.period.toNat + η.width) ((g - 1) * η.period.toNat + η.period.toNat)
    (by omega)
  have fFr2 := not_of_cellStart_zero (rotate (η.compose C)) (η.period.toNat + η.width)
    ((g - 1) * η.period.toNat + η.period.toNat) (by omega)
  exact ⟨⟨⟨fF1, fF2⟩, b1F, b2F⟩, ⟨⟨fFr1, fFr2⟩, b1Fr, b2Fr⟩, ⟨hHf, b1H, b2H⟩, ⟨hHr, b1Hr, b2Hr⟩⟩

end SkewRestorationBash
