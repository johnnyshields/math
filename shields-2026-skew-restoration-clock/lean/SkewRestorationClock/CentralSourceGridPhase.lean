/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralChainPhase
import SkewRestorationClock.CentralPlacedGeometry

/-!
# Absolute phase of the original pure-cell placements

The ordered chain phase is applied to the actual located interior component,
whose absolute minimum was recovered from the original physical flags.
-/

namespace SkewRestorationClock

open SkewGluing SkewRibbonPeriod

/-- Exact span and absolute start of every high cell in one original directed
read. A reflected read is treated by its own original whole equality. -/
theorem original_pure_cell_placed_grid_phase {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C D : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hdis : SkewAreaInduction.HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hD : IsConnectedSkew D) (hwhole : cellSchur D = cellSchur (η.compose C))
    {a b : ℕ} (hPlaced : PlacedPositiveComponent (chartBeta D) a b)
    (hhigh : a + η.period.toNat ≤ b) :
    let p := η.period.toNat
    b = a + (p + η.width) ∧ p ∣ a := by
  let p := η.period.toNat
  obtain ⟨m, E, he, en, hlen, ha, hb, e, hr, hc⟩ := hPlaced
  let S := SkewCoframeRigidity.Coframe.span E
  have hLast : b + 1 = a + (S + 1) := by dsimp [S]; omega
  have hcut : HasPhysicalSquareCutBefore D (a + (S + 1)) := by
    change HasPhysicalSquareCutBefore D (b + 1) at hb
    rwa [hLast] at hb
  obtain ⟨Y, hY, _, hspan, _, hminimum⟩ := central_actual_component_of_full_placement hD E he en rfl
    ha hcut e hr hc
  have hpY : p ≤ span Y := by dsimp [p, S] at *; omega
  have hco := (pure_cell_high_whole_iff hη hC hC₂ hdis hD hwhole hY).mp hpY
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
  have hspanη : span η.E = p + η.width := by
    have hc := hη.1.span_eq
    have hp := Int.toNat_of_nonneg hη.period_pos.le
    change (span η.E : ℤ) = η.period + η.width at hc
    omega
  have hsp := (span_eq_of_cellSchur_eq hYc hη.1.1 hco).trans hspanη
  have hlen' : b = a + S := hlen
  have hsp' : span Y = S := hspan
  have hspanY : b = a + (p + η.width) := by omega
  obtain ⟨j, hj⟩ := central_actual_cell_grid_phase hη hq hC hC₂ hdis hne hD hwhole hY hco
  have hp0 : (0 : ℤ) < (p : ℤ) := by
    have hp := Int.toNat_of_nonneg hη.period_pos.le
    have hh := hη.period_pos
    omega
  have hja : (a : ℤ) = j * (p : ℤ) := hminimum.symm.trans hj
  have hj0 : 0 ≤ j := by
    by_contra! hneg
    have hp' := mul_neg_of_neg_of_pos hneg hp0
    omega
  refine ⟨hspanY, j.toNat, ?_⟩
  apply Int.ofNat_injective
  change (a : ℤ) = ((p * j.toNat : ℕ) : ℤ)
  rw [Nat.cast_mul, Int.toNat_of_nonneg hj0]
  exact hja.trans (mul_comm _ _)

end SkewRestorationClock
