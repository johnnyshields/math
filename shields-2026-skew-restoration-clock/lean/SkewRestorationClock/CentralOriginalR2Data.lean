/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralActualEntrance

/-!
# Physical data for the adjacent original central derivative

The occupied and vacant cases use the same grid square cut return. At an
occupied left boundary the genuine exceptional row is kept, with the
physical monic denominator and its omitted-raw numerator. At the right
boundary this row is outside the retained output interval.
-/

namespace SkewRestorationClock

open SkewGluing SkewRibbonPeriod
open SkewAreaInduction (HasDiscreteInterior nativeCut_of_hwd_pred)
open SkewCoframeRigidity.Coframe (CohField cohLetters topQuotientOf)
open SkewCoframeRigidity.FixedCap (letterField)

private theorem actual_vacant_grid_cut {D : Diagram} {c S l : ℕ}
    (h : GridBoundaryReturn D c S l) (hv : ¬ PlacedPositiveComponent (chartBeta D) c (c + S)) :
    HasPhysicalSquareCutBefore D (c + l) := by
  classical
  change (if decide (PlacedPositiveComponent (chartBeta D) c (c + S)) then
    CellSlotPrivateCut (chartBeta D) c S l else HasPhysicalSquareCutBefore D (c + l)) at h
  simpa [hv] using h

/-- The original first affine band and the true low prefix, with either
possible first-cell allocation. The scalar is that of the actual original
native child in the fixed-unit physical field. -/
theorem central_original_first_band {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty) (hD : IsConnectedSkew D)
    (hwhole : cellSchur D = cellSchur (η.compose C)) {n : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hgrid : GridBoundaryReturn D η.period.toNat (η.period.toNat + η.width) η.period.toNat) :
    let p := η.period.toNat
    let S := p + η.width
    let χ := topQuotientOf physicalLetters (chartBeta η.E)
    let G := wholePhysicalCoframeCap (cellProfile D).2 hTop
    (∀ k < p, G.coefficients k ∈ letterField p) ∧ CentralFirstBandAffine G p S χ ∧
      ∃ γ, γ ∈ centralOtherRaws S ∧ χ = cohLetters S + γ := by
  let p := η.period.toNat
  let S := p + η.width
  let χ := topQuotientOf physicalLetters (chartBeta η.E)
  have hp : 0 < p := by have h := hη.period_pos; dsimp only [p]; omega
  have hpS : p ≤ S := Nat.le_add_right _ _
  have hS : span η.E = S := by
    apply Int.ofNat_injective
    have he := hη.1.span_eq
    change (span η.E : ℤ) = η.period + (η.width : ℤ) at he
    change (span η.E : ℤ) = ((p + η.width : ℕ) : ℤ)
    rw [Nat.cast_add, Int.toNat_of_nonneg hη.period_pos.le]
    exact he
  obtain ⟨hpD, hh, _⟩ := pure_cell_original_end_heights hη hq hC
    (two_le_span_of_two_le_card hC hC₂) hD hwhole
  have hLeft : HasPhysicalSquareCutBefore D p := nativeCut_of_hwd_pred hD hp hpD hh
  obtain ⟨⟨γ, hγ, hχ⟩, hχ₀, _⟩ := actual_physical_top_laurent_affine hη.1.1 hS
  refine ⟨whole_central_initial_coefficients_low hTop hLeft, ?_, γ, hγ, hχ⟩
  by_cases hOcc : PlacedPositiveComponent (chartBeta D) p (p + S)
  · obtain ⟨_, hw, ⟨A⟩⟩ := central_pure_cell_occupied_grid_receipt hη hq hC hC₂ hd hne hD
      hwhole hTop (Or.inr rfl) hOcc
    exact central_occupied_first_band_of_receipt hTop hp hw A
  · have hRight : HasPhysicalSquareCutBefore D (2 * p) := by
      rw [two_mul]
      exact actual_vacant_grid_cut hgrid hOcc
    exact whole_central_first_band_affine_free hTop hp hpS hLeft hRight χ γ hχ hγ hχ₀

/-- The full left and right boundary data for the original R1/R2 projection.
In the vacant case the entire rectangle is zero. In the occupied case the
complete stencil remains, and a nonzero exceptional row gives the exact
high-terminal receipt needed for the incoming column. -/
theorem central_original_adjacent_grid_geometry {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (interior C).Nonempty) (hD : IsConnectedSkew D)
    (hwhole : cellSchur D = cellSchur (η.compose C)) {n d : ℕ} (c : Fin (n + 1))
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : η.period.toNat = η.width + 1 + d)
    (ha : c.val + (η.width + 1) + d ≤ n + 1)
    (hb : c.val + η.period.toNat + (η.width + 1) + d ≤ n + 1)
    (hw : c.val + ((η.period.toNat + η.width) + 1) ≤ n + 1)
    (hLeft : GridBoundaryReturn D c.val (η.period.toNat + η.width) (η.width + 1))
    (hPrivate : GridBoundaryReturn D c.val (η.period.toNat + η.width) η.period.toNat)
    (hRight : GridBoundaryReturn D (c.val + η.period.toNat)
      (η.period.toNat + η.width) η.period.toNat) :
    let p := η.period.toNat
    let S := p + η.width
    let χ := topQuotientOf physicalLetters (chartBeta η.E)
    let G := wholePhysicalCoframeCap (cellProfile D).2 hTop
    (∀ (k : Fin (n + 1)) (j : Fin d), k.val < c.val + (η.width + 1) → k ≠ c →
      G.normalized k (strideWindow ha j) = 0) ∧
    (∀ (i : Fin d) (k : Fin (n + 1)), c.val + p + p ≤ k.val →
      G.normalized (strideWindow hb i) k = 0) ∧
    (∀ j : Fin d, ∃ num : CohField, num ∈ centralOtherRaws S ∧
      G.normalized c (strideWindow ha j) = -num * χ⁻¹) ∧
    ((∃ j : Fin d, G.normalized c (strideWindow ha j) ≠ 0) →
      Nonempty (CentralHighTerminalReceipt (p := p) G hw χ)) := by
  let p := η.period.toNat
  let S := p + η.width
  let χ := topQuotientOf physicalLetters (chartBeta η.E)
  let G := wholePhysicalCoframeCap (cellProfile D).2 hTop
  have hp₀ : 0 < p := by have h := hη.period_pos; dsimp only [p]; omega
  have hLslot (j : Fin d) : c.val + (η.width + 1) ≤ (strideWindow ha j).val := by
    change c.val + (η.width + 1) ≤ c.val + (η.width + 1) + j.val
    omega
  have hRslot (j : Fin d) : (strideWindow hb j).val < c.val + p + p := by
    have hj := j.isLt
    change c.val + p + (η.width + 1) + j.val < c.val + p + p
    omega
  have hR : ∀ (i : Fin d) (k : Fin (n + 1)), c.val + p + p ≤ k.val →
      G.normalized (strideWindow hb i) k = 0 := by
    by_cases hOcc : PlacedPositiveComponent (chartBeta D) (c.val + p) (c.val + p + S)
    · obtain ⟨_, hw', ⟨A⟩⟩ := central_pure_cell_occupied_grid_receipt hη hq hC hC₂ hd hne hD
        hwhole hTop (Or.inr rfl) hOcc
      exact central_r1_occupied_right G hp hb hw' A.cell
    · have hCut : HasPhysicalSquareCutBefore D (c.val + p + p) :=
        actual_vacant_grid_cut hRight hOcc
      have hz := central_normalized_zero_cut_of_actual hTop hCut
      exact fun i k hk => hz (strideWindow hb i) k (hRslot i) hk
  by_cases hOcc : PlacedPositiveComponent (chartBeta D) c.val (c.val + S)
  · obtain ⟨_, hw', ⟨A⟩⟩ := central_pure_cell_occupied_grid_receipt hη hq hC hC₂ hd hne hD
      hwhole hTop (Or.inl rfl) hOcc
    have hNum := central_occupied_numerator_omits hTop hp₀ hw' A
    obtain ⟨hCut, hRow⟩ := central_r1_occupied_left G c hp ha hw' A.cell hNum
    refine ⟨hCut, hR, hRow, fun _ => ?_⟩
    obtain ⟨_, _, _, _, hRec⟩ := central_pure_cell_terminal_receipt hη hC hC₂ hd hD hwhole
      hTop hw hOcc hRight hLeft hPrivate
    exact hRec
  · have hCut : HasPhysicalSquareCutBefore D (c.val + (η.width + 1)) :=
      actual_vacant_grid_cut hLeft hOcc
    have hz := central_normalized_zero_cut_of_actual hTop hCut
    have hRow (j : Fin d) : G.normalized c (strideWindow ha j) = 0 :=
      hz c (strideWindow ha j) (by omega) (hLslot j)
    refine ⟨fun k j hk _ => hz k (strideWindow ha j) hk (hLslot j), hR, ?_, ?_⟩
    · intro j
      exact ⟨0, (centralOtherRaws S).zero_mem, by rw [hRow j, neg_zero, zero_mul]⟩
    · rintro ⟨j, hj⟩
      exact (hj (hRow j)).elim

end SkewRestorationClock
