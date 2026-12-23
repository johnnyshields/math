/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCommonWindows

/-!
# Step 6: the inner of every noncell child is the cell child

A noncell high child `Y_i = A ∘_{ω_i} E_i` of the mate has the first `p` coefficients of its
normalized coframe equal to those of `E_i`, whatever the outer; by the cancellation `g_Y = g_H` these
are the mate's.  A cell high child `Y_c` with the same Schur function has the same `p`-coframe, and
both diagrams have span `p + w < 2p`, so their profiles agree: the inner is the cell child.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

theorem noncell_inner_eq_cell_child {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) {ωi : MarkedInner} (hωi : ωi.IsLegal)
    (hper : ωi.period = η.period) {Yi Yc : Diagram}
    (hYi : Yi ∈ edgeComponents (interior H)) (hhi : η.period.toNat ≤ span Yi)
    (hch : ChildThrough ωi Yi)
    (hYc : Yc ∈ edgeComponents (interior H)) (hhc : η.period.toNat ≤ span Yc)
    (hsch : cellSchur Yc = cellSchur ωi.E) :
    cellProfile ωi.E = cellProfile Yc := by
  have hq' : 2 ≤ ωi.period := by rw [hper]; exact hq
  have hpt : ωi.period.toNat = η.period.toNat := by rw [hper]
  obtain ⟨A, v, hA, hYe⟩ := hch
  obtain ⟨c1, -⟩ := high_component_caps_eq_mate hη hq hD hD2 hH hwhole hYi hhi
  obtain ⟨c2, -⟩ := high_component_caps_eq_mate hη hq hD hD2 hH hwhole hYc hhc
  have hEc := hωi.1.1
  have hYcc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hYc
  have hz : IsConnectedSkew ({(0, 0)} : Diagram) := isConnectedSkew_singleton (0, 0)
  have hc0 : (⟨{(0, 0)}, ωi⟩ : Chart).IsChartOf (ωi.compose {(0, 0)}) := ⟨0, by simp [Chart.parent, SkewGluing.translate_zero]⟩
  have hcY : (⟨A, ωi⟩ : Chart).IsChartOf Yi := ⟨v, by rw [hYe]; rfl⟩
  have hcomp : ωi.compose {(0, 0)} = translate (ωi.origin {(0, 0)} (0, 0)) ωi.E :=
    MarkedInner.compose_singleton' ωi (0, 0)
  have hspanE : span ωi.E < 2 * η.period.toNat := by
    have hs := hωi.1.span_eq
    have hw := hωi.2.2.1.2
    have hpz := Int.toNat_of_nonneg hωi.period_pos.le
    have : (span ωi.E : ℤ) = ωi.period + ωi.width := hs
    rw [← hpt]
    change (ωi.width : ℤ) < ωi.period at hw
    omega
  refine pure_cell_profile_eq_of_directed_prefix hEc hYcc hsch.symm hspanE ?_
  intro k hk
  have e1 := (chart_end_coframes_eq hωi hq' hA hz hcY hc0 (k := k) (by rw [hpt]; exact hk)).1
  rw [hcomp, cellPhysicalCoframe_translate hEc] at e1
  exact e1.symm.trans ((c1 k hk).trans (c2 k hk).symm)
