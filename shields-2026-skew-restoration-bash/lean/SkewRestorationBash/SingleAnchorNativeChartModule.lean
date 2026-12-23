/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SingleAnchorNativeOpposite

/-!
# The opposite module at an arbitrary anchor position, from a native forward chart

`single_anchor_opposite_module_of_native_gauges` takes the finite native gauges as data.  When the
forward comparison diagram \(G\) and the whole-equal source \(F\) are both charts of the same
coherent marked inner, the grid quotient of their coframes is supplied by the native charts
(`periodic_quotient_of_native_charts`), so no gauge is assumed.  The position \(a\) of the anchor is
arbitrary; the diagram \(G\), its literal anchor and the agreement of its coframe with that of
\(H\) before \(a\) are the inputs.  The conclusion is the opposite directional module modulo
\(z^{\min(b,a+S+1)}\) with \(S=\operatorname{span}Y\), which includes degree \(a+S\) when it lies
before the opposite cut \(b\).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open scoped Polynomial

/-- **The opposite directional module from a native forward chart.** -/
theorem single_anchor_opposite_module_of_native_forward_chart {F H G Y Z A T : Diagram}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hG : IsConnectedSkew G)
    (hwhole : cellSchur F = cellSchur H)
    {ω : MarkedInner} (hω : ω.IsLegal) (hp : 2 ≤ ω.period) {s t : ℤ} (hphase : ω.HasPhases s t)
    (hA : IsConnectedSkew A) (hT : IsConnectedSkew T)
    (hFPlot : (⟨A, ω⟩ : Chart).IsChartOf F) (hGPlot : (⟨T, ω⟩ : Chart).IsChartOf G)
    (hY : Y ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hZ : Z ∈ edgeComponents (SkewRibbonPeriod.interior G))
    {a C : ℕ} (hC : C = a + span Y)
    (hYpos : minContent Y = minContent H + (a : ℤ))
    (hZpos : minContent Z = minContent G + (a : ℤ))
    {v : ℤ × ℤ} (hZY : Z = translate v Y)
    (hStart : ∀ i < a, (cellPhysicalCoframe H).coeff i = (cellPhysicalCoframe G).coeff i)
    {b n : ℕ} (hL : min b (C + 1) ≤ span F) (hn : min b (C + 1) ≤ n * ω.period.toNat)
    (hnA : n ≤ span A) (hnT : n ≤ span T) :
    ∃ Q : PhysicalCoframeField[X], NativeGridSupported ω.period.toNat Q.coeff ∧
      ∀ j < min b (C + 1), (cellPhysicalCoframe (rotate H)).coeff j =
        (cellPhysicalCoframe (rotate F) * Q).coeff j := by
  obtain ⟨Q, hQp, hQ⟩ := periodic_quotient_of_native_charts hω hp hphase hA hT hFPlot hGPlot hnA hnT
  exact ⟨Q, hQp, single_anchor_opposite_module_of_forward_prefix hF hH hwhole hL Q
    (single_anchor_forward_prefix_of_literal_comparison hH hG hY hZ hC hYpos hZpos hZY hStart)
    (fun j hj => hQ j (lt_of_lt_of_le hj hn))⟩

end SkewRestorationBash
