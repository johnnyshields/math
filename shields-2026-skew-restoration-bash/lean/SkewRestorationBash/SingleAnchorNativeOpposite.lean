/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PeriodicNativeQuotient
import SkewRestorationBash.SingleAnchorForwardComparison

/-!
# The opposite module from the actual native source

The comparison supplies enough complete periods to include the anchor's
last row, even when the inclusive cutoff is a grid boundary. The grid quotient
is produced by the two actual native charts. Recognition and allocation of
the long words are separate from this physical module calculation.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open scoped Polynomial

private theorem forward_comparison_outer_span {B : Diagram} (hB : IsConnectedSkew B) :
    span (thickenedCoarse B) = span B + 2 := by
  have h := span_eq_of_isConnectedSkew (thickened_coarse_isConnectedSkew hB)
  have hB' := span_eq_of_isConnectedSkew hB
  rw [(thickened_coarse_extrema hB).1, (thickened_coarse_extrema hB).2] at h
  omega

/-- The original arbitrary-width case-(a) opposite directional module from a
returned one-period exterior and the actual lower chart. In particular it
recovers the whole directional module if `b ≤ p + span Y + 1`, and includes
degree `p + span Y` whenever that degree lies before the actual opposite cut. -/
theorem single_anchor_horizontal_opposite_of_native_source {F H Y A B : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    {ω : MarkedInner} (hω : ω.IsLegal) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    {s t : ℤ} (hphase : ω.HasPhases s t)
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hFPlot : (⟨A, ω⟩ : Chart).IsChartOf F)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hYPlot : (⟨B, ω⟩ : Chart).IsChartOf Y)
    (hpos : minContent Y = minContent H + ω.period)
    (hAspan : span B + 2 ≤ span A)
    (hShort : ∀ i < ω.period.toNat,
      (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe Y).coeff i)
    {b : ℕ} (hb : b ≤ span F) :
    ∃ Q : PhysicalCoframeField[X], NativeGridSupported ω.period.toNat Q.coeff ∧
      ∀ i < min b (ω.period.toNat + span Y + 1),
        (cellPhysicalCoframe (rotate H)).coeff i = (cellPhysicalCoframe (rotate F) * Q).coeff i := by
  let p := ω.period.toNat
  let N := span B + 2
  let T := thickenedCoarse B
  let G := ω.compose T
  have hT := thickened_coarse_isConnectedSkew hB
  have hTspan : N ≤ span T := (forward_comparison_outer_span hB).ge
  have hGPlot : (⟨T, ω⟩ : Chart).IsChartOf G := ⟨0, translate_zero.symm⟩
  have hz : (p : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hw : ω.width + 1 ≤ p := by
    have hwidth : (ω.width : ℤ) < (p : ℤ) := by rw [hz]; exact hω.2.2.1.2
    exact Nat.succ_le_of_lt (by exact_mod_cast hwidth)
  have hYspan : span Y = span B * p + ω.width := by
    obtain ⟨v, hv⟩ := hYPlot
    change Y = translate v (ω.compose B) at hv
    have he : (span Y : ℤ) = ((span B * p + ω.width : ℕ) : ℤ) := by
      rw [hv, span_translate, MarkedInner.span_compose_Z hω hB, Nat.cast_add, Nat.cast_mul, hz] <;>
        rfl
    exact_mod_cast he
  have hLimit : p + span Y + 1 ≤ N * p := by
    calc
      _ = (span B + 1) * p + (ω.width + 1) := by rw [hYspan]; ring
      _ ≤ (span B + 1) * p + p := Nat.add_le_add_left hw _
      _ = N * p := by dsimp only [N]; ring
  obtain ⟨Q, hQp, hQ⟩ := periodic_quotient_of_native_charts hω hp hphase hA hT hFPlot hGPlot
    hAspan hTspan
  have hLift : ∀ i < min b (ω.period.toNat + span Y + 1), (cellPhysicalCoframe F).coeff i =
      (cellPhysicalCoframe (ω.compose (thickenedCoarse B)) * Q).coeff i := by
    intro i hi
    have h1 : i < p + span Y + 1 := lt_of_lt_of_le hi (min_le_right _ _)
    have h2 : i < (span B + 2) * ω.period.toNat := lt_of_lt_of_le h1 hLimit
    have h3 := hQ i h2
    simp only [G, T] at h3
    exact h3
  have hbound : min b (ω.period.toNat + span Y + 1) ≤ span F := (min_le_left _ _).trans hb
  exact single_anchor_horizontal_opposite_module_of_returned_short (b := b) hF hH hs hω ha hp hY hB
    hYPlot hpos hShort hbound Q hQp hLift

end SkewRestorationBash
