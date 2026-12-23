/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildComposition
import SkewRestorationBash.SingleAnchorPartialModule

/-!
# The forward comparison with a one-period shorter end

The coarse thickening realizes an actual native composition that contains the
entire given lower chart at the correct position. Its coframe is compared to
the original mate through the real anchor end, with both cuts unchanged. The
comparison is not substituted for the mate and has no assumed whole equality.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open scoped Polynomial

/-- An actual native comparison in case (a), built using the actual lower
chart of the specified mate. It shares the complete forward coframe through
the anchor's final row, including that row and the initial anchor column. -/
theorem single_anchor_horizontal_comparison_of_returned_short {ω : MarkedInner}
    (hω : ω.IsLegal) (ha : ω.case = .a) (hp : 2 ≤ ω.period) {H Y B : Diagram}
    (hH : IsConnectedSkew H) (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hB : IsConnectedSkew B) (hYB : (⟨B, ω⟩ : Chart).IsChartOf Y)
    (hpos : minContent Y = minContent H + ω.period)
    (hShort : ∀ i < ω.period.toNat,
      (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe Y).coeff i) :
    let G := ω.compose (thickenedCoarse B)
    ∀ i < ω.period.toNat + span Y + 1,
      (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe G).coeff i := by
  intro G
  let A := thickenedCoarse B
  let Z := ω.compose B
  let a := ω.period.toNat
  have hA := thickened_coarse_isConnectedSkew hB
  have hG := hω.isConnectedSkew_compose hA
  have hZ : Z ∈ edgeComponents (SkewRibbonPeriod.interior G) :=
    native_child_is_auxiliary_component hω ha hB
  have haz : (a : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hposZ : minContent Z = minContent G + (a : ℤ) := by
    rw [haz]
    exact (native_auxiliary_child_window hω ha hp hB).1
  have hposY : minContent Y = minContent H + (a : ℤ) := by rwa [haz]
  have hGChart : (⟨A, ω⟩ : Chart).IsChartOf G := ⟨0, translate_zero.symm⟩
  have hStart i (hi : i < a) :
      (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe G).coeff i :=
    (hShort i hi).trans (chart_end_coframes_eq hω hp hB hA hYB hGChart hi).1
  obtain ⟨v, hv⟩ := hYB
  change Y = translate v Z at hv
  have hZY : Z = translate (-v) Y := by
    rw [hv, translate_translate, neg_add_cancel, translate_zero]
  have key := single_anchor_forward_prefix_of_literal_comparison (G := G) (Z := Z)
    hH hG hY hZ (a := a) (C := a + span Y) rfl hposY hposZ hZY hStart
  exact key

/-- The same actual comparison gives the opposite module through the exact
wedge cutoff once the forward native-gauge factors have been supplied. The
only equal-whole pair used is still the original source and specified mate. -/
theorem single_anchor_horizontal_opposite_module_of_returned_short {F H Y B : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    {ω : MarkedInner} (hω : ω.IsLegal) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hB : IsConnectedSkew B) (hYB : (⟨B, ω⟩ : Chart).IsChartOf Y)
    (hpos : minContent Y = minContent H + ω.period)
    (hShort : ∀ i < ω.period.toNat,
      (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe Y).coeff i)
    {b : ℕ} (hL : min b (ω.period.toNat + span Y + 1) ≤ span F)
    (Q : PhysicalCoframeField[X]) (hQp : NativeGridSupported ω.period.toNat Q.coeff)
    (hQ : ∀ i < min b (ω.period.toNat + span Y + 1), (cellPhysicalCoframe F).coeff i =
      (cellPhysicalCoframe (ω.compose (thickenedCoarse B)) * Q).coeff i) :
    ∃ Q : PhysicalCoframeField[X], NativeGridSupported ω.period.toNat Q.coeff ∧
      ∀ i < min b (ω.period.toNat + span Y + 1),
        (cellPhysicalCoframe (rotate H)).coeff i = (cellPhysicalCoframe (rotate F) * Q).coeff i :=
  ⟨Q, hQp, single_anchor_opposite_module_of_forward_prefix hF hH hs hL Q
    (single_anchor_horizontal_comparison_of_returned_short hω ha hp hH hY hB hYB hpos hShort) hQ⟩

end SkewRestorationBash
