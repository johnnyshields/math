/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSourceStarts
import SkewRestorationBash.Exit.StraightHeadCellGeometry

/-!
# A high child of the source starts exactly at the coarse cells

For the source `F = η.compose C`, a placed child starts at the grid `j` exactly when the coarse
pair of `C` at `j` is `(0, 1)`.
-/

namespace SkewRestorationBash

open SkewGluing SkewRibbonPeriod SkewAreaInduction

theorem occ_iff_bits {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {C : Diagram}
    (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hne : (interior C).Nonempty) {j : ℕ} (hj : 1 ≤ j) (hjM : j < span C) :
    PlacedPositiveComponent (chartBeta (η.compose C)) (j * η.period.toNat)
        (j * η.period.toNat + (η.period.toNat + η.width)) ↔
      (coarseX C j = 0 ∧ coarseY C j = 1) := by
  classical
  have hF := hη.isConnectedSkew_compose hC
  have hcells : ∀ Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), Y.card = 1 :=
    (hasDiscreteInterior_iff_singleton_components C).mp hd
  have hz := zero_one_iff_extent hC hcells hj (by
    have : CornerGluing.span C = span C := rfl
    omega)
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hperpos := hη.period_pos
  have hmin := pure_cell_source_high_minima_eq_scaled_contents hη hq hC hC₂ hd hne
  have hspanE : span η.E = η.period.toNat + η.width := by
    have hc := hη.1.span_eq
    change (span η.E : ℤ) = η.period + η.width at hc
    omega
  -- bits iff an interior cell of C on the content `minContent C + j`
  have hbits : (coarseX C j = 0 ∧ coarseY C j = 1) ↔
      minContent C + (j : ℤ) ∈ contents (interior C) := by
    have hcont : minContent C + (j : ℤ) ∈ contents C := by
      have hd' := (isConnectedSkew_iff_diagonal.mp hC).mem_contents_iff
        (k := minContent C + (j : ℤ))
      rw [hd']
      have := span_eq_of_isConnectedSkew hC
      omega
    rw [hz]
    constructor
    · intro h
      have h' : SkewGluing.diagHi C (minContent C + (j : ℤ)) -
          SkewGluing.diagLo C (minContent C + (j : ℤ)) = 1 := h
      have h2 : 2 ≤ height C (minContent C + (j : ℤ)) := by
        unfold SkewGluing.height; omega
      obtain ⟨x, hx, hxc⟩ := exists_interior_of_height hC.1 hcont h2
      exact Finset.mem_image.mpr ⟨x, hx, hxc⟩
    · intro h
      obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp h
      have h2 := height_ge_two_of_interior hx
      rw [hxc] at h2
      have h3 : SkewGluing.diagHi C (minContent C + (j : ℤ)) -
          SkewGluing.diagLo C (minContent C + (j : ℤ)) ≤ 1 :=
        height_le_two hC hcells (minContent C + (j : ℤ))
      have h4 : 1 ≤ SkewGluing.diagHi C (minContent C + (j : ℤ)) -
          SkewGluing.diagLo C (minContent C + (j : ℤ)) := by
        unfold SkewGluing.height at h2; omega
      show SkewGluing.diagHi C (minContent C + (j : ℤ)) -
          SkewGluing.diagLo C (minContent C + (j : ℤ)) = 1
      omega
  rw [hbits]
  constructor
  · intro hP
    obtain ⟨Y, hY, hspan, hm⟩ := cells_placed_component hF hP
    have hhigh : η.period.toNat ≤ span Y := by omega
    have hmem : minContent Y ∈ ((edgeComponents (interior (η.compose C))).filter
        (fun Y => η.period.toNat ≤ span Y)).image minContent :=
      Finset.mem_image.mpr ⟨Y, Finset.mem_filter.mpr ⟨hY, hhigh⟩, rfl⟩
    rw [hmin] at hmem
    obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp hmem
    have e1 : (k - minContent C) * η.period = (j : ℤ) * η.period := by
      have : minContent (η.compose C) + (k - minContent C) * η.period = minContent Y := hfk
      have h2 : (minContent Y - minContent (η.compose C)) = ((j * η.period.toNat : ℕ) : ℤ) := hm
      push_cast at h2
      rw [hpZ] at h2
      linarith
    have e2 : k - minContent C = j := mul_right_cancel₀ hperpos.ne' e1
    have : k = minContent C + j := by omega
    rw [← this]
    exact hk
  · intro hk
    have hmem : minContent (η.compose C) + ((minContent C + (j : ℤ)) - minContent C) * η.period ∈
        ((contents (interior C)).image
          (fun k => minContent (η.compose C) + (k - minContent C) * η.period)) :=
      Finset.mem_image.mpr ⟨minContent C + j, hk, rfl⟩
    rw [← hmin] at hmem
    obtain ⟨Y, hY, hYm⟩ := Finset.mem_image.mp hmem
    obtain ⟨hYi, hYh⟩ := Finset.mem_filter.mp hY
    have hP := cells_component_placed hF hYi
    have hwF : cellSchur (η.compose C) = cellSchur (η.compose C) := rfl
    have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hYi
    have hco := (pure_cell_high_whole_iff hη hC hC₂ hd hF rfl hYi).mp hYh
    have hsp : span Y = η.period.toNat + η.width :=
      (span_eq_of_cellSchur_eq hYc hη.1.1 hco).trans hspanE
    rw [hsp] at hP
    have hoff : (minContent Y - minContent (η.compose C)).toNat = j * η.period.toNat := by
      have : minContent Y - minContent (η.compose C) = (j : ℤ) * η.period := by
        rw [hYm]; ring
      rw [this, ← hpZ, ← Nat.cast_mul]
      exact Int.toNat_natCast _
    rw [hoff] at hP
    exact hP

end SkewRestorationBash
