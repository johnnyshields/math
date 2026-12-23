/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsPackedCount
import SkewRestorationClock.CentralSourceGridPhase
import SkewRestorationClock.Exit.StraightHeadFreeGridCount

/-!
# Packed sources have no free grid for the mate
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod

/-- A placed block lies strictly inside the mate. -/
theorem cells_placed_lt_span {H : Diagram} (hH : IsConnectedSkew H) {q S : ℕ}
    (hP : PlacedPositiveComponent (chartBeta H) q (q + S)) : q + S < span H := by
  obtain ⟨m, E, he, en, hS, h1, h2, e, hr, hc⟩ := hP
  have hSE : SkewCoframeRigidity.Coframe.span E = S := by omega
  subst hSE
  have hl : E.col (Fin.last m) = 0 := en
  have hrow0 : E.row 0 = (SkewCoframeRigidity.Coframe.span E : ℤ) :=
    SkewCoframeRigidity.Coframe.row_zero_eq E hl
  have hspB : SkewCoframeRigidity.Coframe.span (chartBeta H) = span H := by
    apply Int.ofNat_injective
    exact (SkewCoframeRigidity.Coframe.row_zero_eq (chartBeta H)
      (cellProfile H).2.zeta_last).symm.trans (SkewRibbonPeriod.span_eq_xi_zero hH).symm
  have h0 := hr 0
  have h3 := SkewCoframeRigidity.Coframe.rowPos_lt_span (chartBeta H) (e 0).val
  rw [hspB] at h3
  omega

open scoped Classical in
/-- The starts of the mate lie on the grid, so their number is the sum of the grid start
indicators. -/
theorem cells_grid_sum {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwH : cellSchur H = cellSchur (η.compose C))
    {w M : ℕ} (hN : span H = M * η.period.toNat + η.width) (hw : w = η.width) :
    ∑ j ∈ Finset.range M, cellsStartIndicator H η.period.toNat (η.period.toNat + η.width) j =
      ((Finset.range (span H)).filter (fun q => PlacedPositiveComponent (chartBeta H) q
        (q + (η.period.toNat + η.width)))).card := by
  have hp : 0 < η.period.toNat := by
    have := hη.period_pos
    omega
  have hset : (Finset.range (span H)).filter (fun q => PlacedPositiveComponent (chartBeta H) q
        (q + (η.period.toNat + η.width))) =
      ((Finset.range M).filter (fun j => PlacedPositiveComponent (chartBeta H)
        (j * η.period.toNat) (j * η.period.toNat + (η.period.toNat + η.width)))).image
        (fun j => j * η.period.toNat) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hqs, hP⟩
      have hph := original_pure_cell_placed_grid_phase hη hq hC hC₂ hdis hne hH hwH hP
        (by omega)
      obtain ⟨j, rfl⟩ := hph.2
      have hlt := cells_placed_lt_span hH hP
      refine ⟨j, ⟨?_, by rwa [mul_comm]⟩, by ring⟩
      rw [hN] at hlt
      by_contra hj
      have hj := not_lt.mp hj
      nlinarith
    · rintro ⟨j, ⟨hj, hP⟩, rfl⟩
      have hlt := cells_placed_lt_span hH hP
      exact ⟨by omega, hP⟩
  rw [hset, Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_right hp h)]
  rw [Finset.card_filter]
  rfl

open scoped Classical in
/-- Every high interior component of the source and of its half-turn is a placed block of the
source's proper beta diagram: the number of placed starts is at least the number of cells of the
source interior. -/
def CellsSourceStartsLower (η : MarkedInner) (C : Diagram) : Prop :=
  (interior C).card ≤ ((Finset.range (span (η.compose C))).filter
      (fun q => PlacedPositiveComponent (chartBeta (η.compose C)) q
        (q + (η.period.toNat + η.width)))).card ∧
  (interior C).card ≤ ((Finset.range (span (rotate (η.compose C)))).filter
      (fun q => PlacedPositiveComponent (chartBeta (rotate (η.compose C))) q
        (q + (η.period.toNat + η.width)))).card

open scoped Classical in
/-- A packed source leaves the mate no free grid: a high child starts at every grid or the one
before it. -/
theorem cells_packed_no_free {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : HasDiscreteInterior C) (hne : (interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwH : cellSchur H = cellSchur (η.compose C))
    (hlow : CellsSourceStartsLower η C)
    (hpack : span C = 2 * (interior C).card + 1)
    (hN : span H = span C * η.period.toNat + η.width) :
    ∀ j : ℕ, 1 ≤ j → j < span C →
      cellsStartIndicator H η.period.toNat (η.period.toNat + η.width) (j - 1) = 1 ∨
        cellsStartIndicator H η.period.toNat (η.period.toNat + η.width) j = 1 := by
  have hF := hη.isConnectedSkew_compose hC
  have hp : 0 < η.period.toNat := by
    have := hη.period_pos
    omega
  have hstarts := cells_mate_starts_eq hη hC hC₂ hdis hF hH rfl hwH.symm hlow.1 hlow.2
  have hsum := cells_grid_sum hη hq hC hC₂ hdis hne hH hwH hN rfl
  rw [hstarts.1] at hsum
  have hM : 1 ≤ span C := by omega
  set a := cellsStartIndicator H η.period.toNat (η.period.toNat + η.width) with ha
  have h01 : ∀ j, a j ≤ 1 := by
    intro j
    simp only [ha, cellsStartIndicator, cellStart]
    split_ifs <;> omega
  have hcount := free_grid_count (span C) a h01
    (fun j => cellsStart_mul_succ hp j) (cellsStart_zero H _ _)
    (cellsStart_last hH hN hM) hM
  rw [hsum.symm] at hpack
  intro j hj1 hjM
  by_contra hcon
  have h0 : a (j - 1) = 0 := by have := h01 (j - 1); omega
  have h1 : a j = 0 := by have := h01 j; omega
  have hmem : j ∈ (Finset.Ico 1 (span C)).filter fun j => a (j - 1) = 0 ∧ a j = 0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hjM⟩, h0, h1⟩
  have := Finset.card_pos.mpr ⟨j, hmem⟩
  omega

end SkewRestorationClock
