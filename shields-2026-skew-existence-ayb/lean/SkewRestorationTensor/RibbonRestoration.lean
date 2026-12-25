/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/RibbonRestoration.lean (cited tensor)
import SkewRestorationTensor.ChartWordBounds
import SkewRestorationTensor.DivisorHeadline
import SkewRestorationTensor.RibbonEnergyJoin
import SkewRestorationTensor.RibbonPairedTrace

/-!
# Restoration for a ribbon outer at zero overlap

The paired observations of the actual mate give the adjacent and long-edge energy identities.
Their finite cancellation forces stationary private words, so only the two labels at phase zero
can vary. This proves the zero-overlap case of `lem:ribbon`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- A proper empty-overlap chart with ribbon outer restores on the specified connected mate.
The variation count and all chart size conclusions hold on that mate. -/
theorem restore_empty_overlap_ribbon {F H : Diagram} {χ : Chart} {p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H)
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf F) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1) :
    (diagramVariesSet H p).card = 2 ∧
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H ∧ ψ.period = p ∧
        ψ.ω.width = 0 ∧ span ψ.D = span χ.D ∧ span ψ.ω.E = p ∧
        2 ≤ ψ.D.card ∧ ψ.D.card < F.card ∧ 2 ≤ ψ.ω.E.card ∧ ψ.ω.E.card < F.card := by
  obtain ⟨ψ, hψ, hψH, hψp, _⟩ := restore_empty_overlap_ribbon_of_paired_trace_zero
    hF hH hS hχ hch hp hw ribbon fun _ _ _ hd hid =>
      ribbon_mate_polarized_pair_zero hF hH hS hχ hch hp hw ribbon hd hid
  have hV := chart_at_most_two_slots hH hψ hψH hψp
  simpa only [hw, add_zero] using restore_of_at_most_two_slots hχ hp hch hH hS.symm hV

/-- For an empty-overlap ribbon chart with divisor-free inner, only the domino comparison
remains as an input to the prescribed marked-fiber equality. -/
theorem empty_overlap_ribbon_class_eq_of_domino {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hp : χ.period = p) (hw : χ.ω.width = 0)
    (ribbon : ∀ j, j < span χ.D → heightB χ.D j = 1)
    (free : ∀ g, g ∣ p → 1 < g → g < p → ¬ HasProperPitch χ.ω.E g)
    (domino : DominoComparisonStep) :
    {H | connectedClass (cellSchur χ.parent) H} = fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  apply fiber_class_eq_of_divisor_free_and_domino hχ hp free _ domino
  intro H hH
  have hF := hχ.2.2.2.isConnectedSkew_compose hχ.1
  obtain ⟨_, ψ, hψ, hψH, hψp, _⟩ := restore_empty_overlap_ribbon hF hH.1 hH.2.symm hχ
    ⟨0, translate_zero.symm⟩ hp hw ribbon
  exact ⟨ψ, hψ, hψH, hψp⟩

end SkewRestorationTensor
