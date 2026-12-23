/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCommonMark

/-!
# The true first and last periods of the mate are native

With a common mark `ω` through which a high child `Y` of the mate is a chart, the lower and upper
`p`-coframes of the mate equal those of the inner `ω.E` (steps 2 to 4).  Agreement of directed
coframe coefficients through an interior index recovers both closed words there
(`cell_words_eq_of_coframe_prefix`), so the mate's words on the first period, and those of its
half-turn, are the inner's.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

theorem through_inner_caps_up {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) {ω : MarkedInner} (hω : ω.IsLegal)
    (hper : ω.period = η.period) {Y : Diagram} (hY : Y ∈ edgeComponents (interior H))
    (hh : η.period.toNat ≤ span Y) (hch : ChildThrough ω Y) :
    SkewRibbonPeriod.TruncEq η.period.toNat (cellPhysicalCoframe (rotate ω.E))
      (SkewRibbonPeriod.upW (cellProfile H).2 η.period.toNat) := by
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hpt : ω.period.toNat = η.period.toNat := by rw [hper]
  obtain ⟨A, v, hA, hYe⟩ := hch
  obtain ⟨-, c1⟩ := high_component_caps_eq_mate hη hq hD hD2 hH hwhole hY hh
  have hEc := hω.1.1
  have hz : IsConnectedSkew ({(0, 0)} : Diagram) := isConnectedSkew_singleton (0, 0)
  have hc0 : (⟨{(0, 0)}, ω⟩ : Chart).IsChartOf (ω.compose {(0, 0)}) :=
    ⟨0, by simp [Chart.parent, SkewGluing.translate_zero]⟩
  have hcY : (⟨A, ω⟩ : Chart).IsChartOf Y := ⟨v, by rw [hYe]; rfl⟩
  have hcomp : ω.compose {(0, 0)} = translate (ω.origin {(0, 0)} (0, 0)) ω.E :=
    MarkedInner.compose_singleton' ω (0, 0)
  intro k hk
  have e1 := (chart_end_coframes_eq hω hq' hA hz hcY hc0 (k := k) (by rw [hpt]; exact hk)).2
  rw [hcomp, rotate_translate_eq, cellPhysicalCoframe_translate (isConnectedSkew_rotate hEc)] at e1
  exact e1.symm.trans (c1 k hk)

/-- **The true first and last periods of the mate are native.**  Through a common mark, the mate's
closed words below `p`, and those of its half-turn, are the inner's. -/
theorem mate_first_last_words {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) {ω : MarkedInner} (hω : ω.IsLegal)
    (hper : ω.period = η.period) (hwid : ω.width = η.width) {Y : Diagram}
    (hY : Y ∈ edgeComponents (interior H)) (hh : η.period.toNat ≤ span Y)
    (hch : ChildThrough ω Y) :
    (∀ k : ℕ, k < η.period.toNat →
      Xw H (k : ℤ) = Xw ω.E (k : ℤ) ∧ Yw H (k : ℤ) = Yw ω.E (k : ℤ)) ∧
    (∀ k : ℕ, k < η.period.toNat →
      Xw (rotate H) (k : ℤ) = Xw (rotate ω.E) (k : ℤ) ∧
        Yw (rotate H) (k : ℤ) = Yw (rotate ω.E) (k : ℤ)) := by
  obtain ⟨Z, hZ, -, -⟩ := mate_high_component hη hD hD2 hH hwhole hY hh
  obtain ⟨L, -, ctx⟩ := chain_context_of_component hη hq hD hD2 hH hwhole hZ
  obtain ⟨hlow, hup, -⟩ := SkewRibbonPeriod.parent_win ctx
  rw [lowC_eq_cell'] at hlow
  rw [upC_eq_cell' hH] at hup
  have caps := through_inner_caps hη hq hD hD2 hH hwhole hω hper hY hh hch
  have capsU := through_inner_caps_up hη hq hD hD2 hH hwhole hω hper hY hh hch
  have hEc := hω.1.1
  have hpz := Int.toNat_of_nonneg hη.period_pos.le
  have hspanE : (span ω.E : ℤ) = η.period + η.width := by
    have := hω.1.span_eq
    rw [hper, hwid] at this
    exact this
  have hspanH : span H = span D * η.period.toNat + η.width := by
    have hFc := hη.isConnectedSkew_compose hD
    have h1 := span_eq_of_cellSchur_eq hH hFc hwhole
    have h2 := MarkedInner.span_compose_Z hη hD
    have : (span H : ℤ) = ((span D * η.period.toNat + η.width : ℕ) : ℤ) := by
      push_cast
      rw [h1, h2, hpz]
      rfl
    exact_mod_cast this
  have hD2s := two_le_span_of_two_le_card hD hD2
  have hpH : η.period.toNat ≤ span H := by
    have : η.period.toNat ≤ span D * η.period.toNat := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hw := hη.2.2.1.2
  change (η.width : ℤ) < η.period at hw
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · exact cell_words_eq_of_coframe_prefix hH hEc (by omega) (by omega)
      (fun i hi => (hlow i (by omega)).trans (caps i (by omega)).symm)
  · exact cell_words_eq_of_coframe_prefix (isConnectedSkew_rotate hH) (isConnectedSkew_rotate hEc)
      (by rw [span_rotate]; omega) (by rw [span_rotate]; omega)
      (fun i hi => (hup i (by omega)).trans (capsU i (by omega)).symm)

/-- **The true top of the mate is native.**  Through a common mark the mate's closed words at
`M p + r`, `0 ≤ r ≤ w`, are the inner's at `p + r`: the top seam and the terminal window. -/
theorem mate_top_words {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) {ω : MarkedInner} (hω : ω.IsLegal)
    (hper : ω.period = η.period) (hwid : ω.width = η.width) {Y : Diagram}
    (hY : Y ∈ edgeComponents (interior H)) (hh : η.period.toNat ≤ span Y)
    (hch : ChildThrough ω Y) :
    ∀ r : ℕ, r ≤ η.width →
      Xw H (((span D * η.period.toNat + r : ℕ)) : ℤ) = Xw ω.E (((η.period.toNat + r : ℕ)) : ℤ) ∧
      Yw H (((span D * η.period.toNat + r : ℕ)) : ℤ) = Yw ω.E (((η.period.toNat + r : ℕ)) : ℤ) := by
  intro r hr
  obtain ⟨-, hrot⟩ := mate_first_last_words hη hq hD hD2 hH hwhole hω hper hwid hY hh hch
  have hEc := hω.1.1
  have hpz := Int.toNat_of_nonneg hη.period_pos.le
  have hw := hη.2.2.1.2
  change (η.width : ℤ) < η.period at hw
  have hspanE : (span ω.E : ℤ) = η.period + η.width := by
    have := hω.1.span_eq
    rw [hper, hwid] at this
    exact this
  have hspanH : (span H : ℤ) = (span D : ℤ) * η.period + η.width := by
    have hFc := hη.isConnectedSkew_compose hD
    have h1 := span_eq_of_cellSchur_eq hH hFc hwhole
    have h2 := MarkedInner.span_compose_Z hη hD
    rw [h1, h2]
    rfl
  have hk : η.width - r < η.period.toNat := by omega
  obtain ⟨hx, hy⟩ := hrot (η.width - r) hk
  have hxH : (0 : ℤ) ≤ ((span D * η.period.toNat + r : ℕ) : ℤ) := by positivity
  have hxH' : ((span D * η.period.toNat + r : ℕ) : ℤ) ≤ (span H : ℤ) := by
    push_cast
    rw [hspanH, hpz]
    have : (r : ℤ) ≤ η.width := by exact_mod_cast hr
    omega
  have hxE : (0 : ℤ) ≤ ((η.period.toNat + r : ℕ) : ℤ) := by positivity
  have hxE' : ((η.period.toNat + r : ℕ) : ℤ) ≤ (span ω.E : ℤ) := by
    push_cast
    rw [hspanE, hpz]
    have : (r : ℤ) ≤ η.width := by exact_mod_cast hr
    omega
  have rH := terminal_closed_words_rotate hH hxH hxH'
  have rE := terminal_closed_words_rotate hEc hxE hxE'
  have iH : (span H : ℤ) - ((span D * η.period.toNat + r : ℕ) : ℤ) = ((η.width - r : ℕ) : ℤ) := by
    push_cast
    rw [hspanH, hpz, Nat.cast_sub hr]
    ring
  have iE : (span ω.E : ℤ) - ((η.period.toNat + r : ℕ) : ℤ) = ((η.width - r : ℕ) : ℤ) := by
    push_cast
    rw [hspanE, hpz, Nat.cast_sub hr]
    ring
  rw [iH] at rH
  rw [iE] at rE
  refine ⟨?_, ?_⟩
  · rw [← rH.2, ← rE.2]; exact hy
  · rw [← rH.1, ← rE.1]; exact hx

end SkewRestorationBash
