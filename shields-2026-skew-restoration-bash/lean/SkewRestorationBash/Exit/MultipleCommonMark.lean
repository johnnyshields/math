/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleMarkUnique
import SkewRestorationBash.Exit.HalfSpanRecognition

/-!
# One mark for every high child, anchored on a cell child

With a cell child `Y_c` of the mate, the mark carried to `Y_c` has `Y_c` as its inner.  Every other
high child is a chart through that mark: cell children share its profile by the cap cancellation,
and a noncell child is a chart through the source mark or its half-turn, whose inner is the cell
child, so the unique-mark step transfers it.  This is `a22frame:common-windows` for an interior
with a cell component.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)

/-- **`a22frame:common-windows` with a cell child.**  If the mate has a high cell component `Yc`
with the source inner's Schur function, there is a legal mark of the source's period and width,
carried to `Yc`, through which every high component of the mate is a chart. -/
theorem common_mark_with_cell_child {n : ℕ} (hJ : JointPackage n) {F H Yc : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hnl : ¬ LineInner χ.ω)
    (hYc : Yc ∈ edgeComponents (interior H)) (hYcs : cellSchur Yc = cellSchur χ.ω.E) :
    ∃ ω : MarkedInner, ω.IsLegal ∧ ω.period = χ.ω.period ∧ ω.width = χ.ω.width ∧
      CellsCarried χ ω ∧
      ∀ Y ∈ edgeComponents (interior H), χ.ω.period.toNat ≤ span Y → ChildThrough ω Y := by
  obtain ⟨ω, hωl, hE, hper, hwid, hcT, hcar⟩ := cell_child_carried_mark hJ hχ hn hH hYc hYcs
  refine ⟨ω, hωl, hper, hwid, hcar, ?_⟩
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hFc : IsConnectedSkew F := isConnectedSkew_of_isSourceMinimal hχ
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hq0 : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).period_toNat] at hnat
    exact hnat
  have hI := CornerGluing.IsSkew.interior hH.1
  have hI' := CornerGluing.IsSkew.interior hD.1
  have hpt : χ.ω.period.toNat ≤ span Yc := by
    have := span_eq_of_cellSchur_eq (isConnectedSkew_component hI hYc) hω0.1.1 hYcs
    have hs1 := hω0.1.span_eq
    have hpz := Int.toNat_of_nonneg hω0.period_pos.le
    have hw := hω0.2.2.1.1
    change (0 : ℤ) ≤ (χ.ω.width : ℤ) at hw
    have : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hs1
    omega
  intro Y hY hh
  obtain ⟨Z, hZ, hsch, hsp⟩ := mate_high_component hω0 hD hD2 hH hwhole hY hh
  have hZc := isConnectedSkew_component hI' hZ
  have hYc' := isConnectedSkew_component hI hY
  have hYcc := isConnectedSkew_component hI hYc
  by_cases hz : span Z = 1
  · -- a cell child: same profile as `Yc`
    have hZs : cellSchur (χ.ω.compose Z) = cellSchur χ.ω.E := by
      obtain ⟨z0, rfl⟩ := MarkedInner.eq_singleton_of_span_one hZc hz
      rw [χ.ω.compose_singleton', cellSchur_translate]
    have hYs : cellSchur Y = cellSchur Yc := by rw [hsch, hZs, hYcs]
    obtain ⟨c1, -⟩ := high_component_caps_eq_mate hω0 hq0 hD hD2 hH hwhole hY hh
    obtain ⟨c2, -⟩ := high_component_caps_eq_mate hω0 hq0 hD hD2 hH hwhole hYc hpt
    have hspanY : span Y < 2 * χ.ω.period.toNat := by
      have hs1 := hω0.1.span_eq
      have hw := hω0.2.2.1.2
      have hpz := Int.toNat_of_nonneg hω0.period_pos.le
      rw [hz] at hsp
      change (χ.ω.width : ℤ) < χ.ω.period at hw
      omega
    have hprof := pure_cell_profile_eq_of_directed_prefix hYc' hYcc hYs hspanY
      (fun k hk => (c1 k hk).trans (c2 k hk).symm)
    obtain ⟨u, hu⟩ := eq_translate_of_cellProfile_eq hYc' hYcc hprof
    obtain ⟨A, v, hA, hv⟩ := hcT
    exact ⟨A, u + v, hA, by rw [hu, hv, SkewGluing.translate_translate]⟩
  · -- a noncell child
    have hsp2 : 2 ≤ span Z := by have := SkewGluing.span_pos hZc; omega
    have hZ2 : 2 ≤ Z.card := mixFold_two_le_card_of_span hsp2
    have hcardY : (χ.ω.compose Z).card = Y.card :=
      card_eq_of_cellSchur_eq (hω0.isConnectedSkew_compose hZc) hYc' hsch.symm
    have hHF : F.card = H.card := card_eq_of_cellSchur_eq hFc hH hs
    have hlt := SkewRibbonPeriod.card_component_interior_lt (S := H) (by
      obtain ⟨x, hx⟩ := component_nonempty hY
      exact ⟨x, (Finset.mem_filter.mp (component_subset hY hx)).1⟩) hY
    have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr (component_nonempty hY)
    obtain ⟨⟨ψ, hψ, hψc⟩, hfib⟩ := noncell_child_chart hJ (k := Y.card - 1) hχ hnl hZc hZ2 hYc'
      hsch.symm (by omega) (by omega)
    obtain ⟨F', ⟨A, hA, hA2, -, hF'⟩, t, hYt⟩ := hfib
    have hdiff : ∀ ωi : MarkedInner, ωi.IsLegal → ωi.period = χ.ω.period →
        ωi.E = χ.ω.E ∨ ωi.E = SkewGluing.rotate χ.ω.E → ChildThrough ωi Y →
        ChildThrough ω Y := by
      intro ωi hωi hperi hEi hch
      have hsci : cellSchur Yc = cellSchur ωi.E := by
        rcases hEi with h | h
        · rw [h]; exact hYcs
        · rw [h, cellSchur_rotate]; exact hYcs
      have hprof := noncell_inner_eq_cell_child hω0 hq0 hD hD2 hH hwhole hωi hperi hY hh hch hYc
        hpt hsci
      have hEic : IsConnectedSkew ωi.E := hωi.1.1
      obtain ⟨δ, hδ⟩ := eq_translate_of_cellProfile_eq hEic hYcc hprof
      have hωE : ωi.E = translate δ ω.E := by rw [hE]; exact hδ
      exact childThrough_transfer hωl hωi (by rw [hperi, hper]) hωE hch
    rcases hF' with rfl | rfl
    · exact hdiff χ.ω hω0 rfl (Or.inl rfl) ⟨A, t, hA, hYt⟩
    · exact hdiff χ.ω.rotate (MarkedInner.isLegal_rotate hω0) (by rw [MarkedInner.period_rotate])
        (Or.inr rfl) ⟨A, t, hA, hYt⟩

/-- A high noncell child of the mate is a chart through the source mark or its half-turn. -/
theorem noncell_child_through {n : ℕ} (hJ : JointPackage n) {F H Y Z : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hnl : ¬ LineInner χ.ω)
    (hY : Y ∈ edgeComponents (interior H)) (hZc : IsConnectedSkew Z) (hZ2 : 2 ≤ Z.card)
    (hsch : cellSchur Y = cellSchur (χ.ω.compose Z)) :
    ChildThrough χ.ω Y ∨ ChildThrough χ.ω.rotate Y := by
  have hFc : IsConnectedSkew F := isConnectedSkew_of_isSourceMinimal hχ
  have hω0 := hχ.1.2.2.2
  have hI := CornerGluing.IsSkew.interior hH.1
  have hYc' := isConnectedSkew_component hI hY
  have hcardY : (χ.ω.compose Z).card = Y.card :=
    card_eq_of_cellSchur_eq (hω0.isConnectedSkew_compose hZc) hYc' hsch.symm
  have hHF : F.card = H.card := card_eq_of_cellSchur_eq hFc hH hs
  have hlt := SkewRibbonPeriod.card_component_interior_lt (S := H) (by
    obtain ⟨x, hx⟩ := component_nonempty hY
    exact ⟨x, (Finset.mem_filter.mp (component_subset hY hx)).1⟩) hY
  have hYpos : 1 ≤ Y.card := Finset.card_pos.mpr (component_nonempty hY)
  obtain ⟨-, hfib⟩ := noncell_child_chart hJ (k := Y.card - 1) hχ hnl hZc hZ2 hYc'
    hsch.symm (by omega) (by omega)
  obtain ⟨F', ⟨A, hA, hA2, -, hF'⟩, t, hYt⟩ := hfib
  rcases hF' with rfl | rfl
  · exact Or.inl ⟨A, t, hA, hYt⟩
  · exact Or.inr ⟨A, t, hA, hYt⟩

/-- The `p`-caps of the inner of a chart through a mark are the mate's windows. -/
theorem through_inner_caps {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {D H : Diagram} (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) {ω : MarkedInner} (hω : ω.IsLegal)
    (hper : ω.period = η.period) {Y : Diagram} (hY : Y ∈ edgeComponents (interior H))
    (hh : η.period.toNat ≤ span Y) (hch : ChildThrough ω Y) :
    SkewRibbonPeriod.TruncEq η.period.toNat (cellPhysicalCoframe ω.E)
      (SkewRibbonPeriod.lowW (cellProfile H).2 η.period.toNat) := by
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hpt : ω.period.toNat = η.period.toNat := by rw [hper]
  obtain ⟨A, v, hA, hYe⟩ := hch
  obtain ⟨c1, -⟩ := high_component_caps_eq_mate hη hq hD hD2 hH hwhole hY hh
  have hEc := hω.1.1
  have hz : IsConnectedSkew ({(0, 0)} : Diagram) := isConnectedSkew_singleton (0, 0)
  have hc0 : (⟨{(0, 0)}, ω⟩ : Chart).IsChartOf (ω.compose {(0, 0)}) :=
    ⟨0, by simp [Chart.parent, SkewGluing.translate_zero]⟩
  have hcY : (⟨A, ω⟩ : Chart).IsChartOf Y := ⟨v, by rw [hYe]; rfl⟩
  have hcomp : ω.compose {(0, 0)} = translate (ω.origin {(0, 0)} (0, 0)) ω.E :=
    MarkedInner.compose_singleton' ω (0, 0)
  intro k hk
  have e1 := (chart_end_coframes_eq hω hq' hA hz hcY hc0 (k := k) (by rw [hpt]; exact hk)).1
  rw [hcomp, cellPhysicalCoframe_translate hEc] at e1
  exact e1.symm.trans (c1 k hk)

/-- **`a22frame:common-windows`, anchored on a noncell child.**  If some high component `Y0` of the
mate is a noncell child, the inner of its chart is the common inner `E†`: the source mark or its
half-turn is one mark through which every high component of the mate is a chart. -/
theorem common_mark_noncell_anchor {n : ℕ} (hJ : JointPackage n) {F H Y0 Z0 : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hn : F.card = n + 1) (hH : IsConnectedSkew H)
    (hs : cellSchur F = cellSchur H) (hnl : ¬ LineInner χ.ω)
    (hY0 : Y0 ∈ edgeComponents (interior H)) (hZ0 : Z0 ∈ edgeComponents (interior χ.D))
    (hZ02 : 2 ≤ span Z0) (hsch0 : cellSchur Y0 = cellSchur (χ.ω.compose Z0)) :
    ∃ ω : MarkedInner, ω.IsLegal ∧ ω.period = χ.ω.period ∧ ω.width = χ.ω.width ∧
      (ω = χ.ω ∨ ω = χ.ω.rotate) ∧
      ∀ Y ∈ edgeComponents (interior H), χ.ω.period.toNat ≤ span Y → ChildThrough ω Y := by
  obtain ⟨hproper, ⟨t0, ht0⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  have hFc : IsConnectedSkew F := isConnectedSkew_of_isSourceMinimal hχ
  have hwhole : cellSchur H = cellSchur (χ.ω.compose χ.D) := by
    rw [← hs, ht0, cellSchur_translate]
    rfl
  have hq0 : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hω0⟩).period_toNat] at hnat
    exact hnat
  have hI := CornerGluing.IsSkew.interior hH.1
  have hI' := CornerGluing.IsSkew.interior hD.1
  have hpz := Int.toNat_of_nonneg hω0.period_pos.le
  have hspanE : span χ.ω.E < 2 * χ.ω.period.toNat := by
    have hs1 := hω0.1.span_eq
    have hw := hω0.2.2.1.2
    change (χ.ω.width : ℤ) < χ.ω.period at hw
    have : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hs1
    omega
  have info : ∀ ωi : MarkedInner, (ωi = χ.ω ∨ ωi = χ.ω.rotate) →
      ωi.IsLegal ∧ ωi.period = χ.ω.period ∧ ωi.width = χ.ω.width ∧
        cellSchur ωi.E = cellSchur χ.ω.E ∧ span ωi.E = span χ.ω.E := by
    rintro ωi (rfl | rfl)
    · exact ⟨hω0, rfl, rfl, rfl, rfl⟩
    · exact ⟨MarkedInner.isLegal_rotate hω0, MarkedInner.period_rotate _,
        MarkedInner.width_rotate _, cellSchur_rotate _, span_rotate⟩
  have hc0 := noncell_child_through hJ hχ hn hH hs hnl hY0 (isConnectedSkew_component hI' hZ0)
    (mixFold_two_le_card_of_span hZ02) hsch0
  have hcard0 : ∃ ω0 : MarkedInner, (ω0 = χ.ω ∨ ω0 = χ.ω.rotate) ∧ ChildThrough ω0 Y0 := by
    rcases hc0 with h | h
    · exact ⟨χ.ω, Or.inl rfl, h⟩
    · exact ⟨χ.ω.rotate, Or.inr rfl, h⟩
  obtain ⟨ω0, hω0m, hch0⟩ := hcard0
  obtain ⟨hl0, hp0, hw0, hs0, hsp0⟩ := info ω0 hω0m
  have hh0 : χ.ω.period.toNat ≤ span Y0 := by
    have hc : (span (χ.ω.compose Z0) : ℤ) = (span Z0 : ℤ) * χ.ω.period + χ.ω.widthZ :=
      MarkedInner.span_compose_Z hω0 (isConnectedSkew_component hI' hZ0)
    have hsy := span_eq_of_cellSchur_eq (isConnectedSkew_component hI hY0)
      (hω0.isConnectedSkew_compose (isConnectedSkew_component hI' hZ0)) hsch0
    have hw : (0 : ℤ) ≤ χ.ω.widthZ := by change (0 : ℤ) ≤ (χ.ω.width : ℤ); positivity
    have : χ.ω.period ≤ (span Z0 : ℤ) * χ.ω.period + χ.ω.widthZ := by
      have := hω0.period_pos
      nlinarith
    omega
  have caps0 := through_inner_caps hω0 hq0 hD hD2 hH hwhole hl0 hp0 hY0 hh0 hch0
  refine ⟨ω0, hl0, hp0, hw0, hω0m, ?_⟩
  intro Y hY hh
  obtain ⟨Z, hZ, hsch, hsp⟩ := mate_high_component hω0 hD hD2 hH hwhole hY hh
  have hZc := isConnectedSkew_component hI' hZ
  have hYc' := isConnectedSkew_component hI hY
  have hE0c : IsConnectedSkew ω0.E := hl0.1.1
  by_cases hz : span Z = 1
  · have hZs : cellSchur (χ.ω.compose Z) = cellSchur χ.ω.E := by
      obtain ⟨z0, rfl⟩ := MarkedInner.eq_singleton_of_span_one hZc hz
      rw [χ.ω.compose_singleton', cellSchur_translate]
    have hYs : cellSchur Y = cellSchur ω0.E := by rw [hsch, hZs, hs0]
    obtain ⟨c1, -⟩ := high_component_caps_eq_mate hω0 hq0 hD hD2 hH hwhole hY hh
    have hspanY : span Y < 2 * χ.ω.period.toNat := by
      rw [hz] at hsp
      have hs1 := hω0.1.span_eq
      have hw := hω0.2.2.1.2
      change (χ.ω.width : ℤ) < χ.ω.period at hw
      omega
    have hprof := pure_cell_profile_eq_of_directed_prefix hE0c hYc' hYs.symm (by omega)
      (fun k hk => (caps0 k hk).trans (c1 k hk).symm)
    obtain ⟨u, hu⟩ := eq_translate_of_cellProfile_eq hYc' hE0c hprof.symm
    refine ⟨{(0, 0)}, u - ω0.origin {(0, 0)} (0, 0), isConnectedSkew_singleton (0, 0), ?_⟩
    rw [MarkedInner.compose_singleton', SkewGluing.translate_translate, hu]
    congr 1
    abel
  · have hsp2 : 2 ≤ span Z := by have := SkewGluing.span_pos hZc; omega
    have hth := noncell_child_through hJ hχ hn hH hs hnl hY hZc (mixFold_two_le_card_of_span hsp2)
      hsch
    have hgo : ∀ ωi : MarkedInner, (ωi = χ.ω ∨ ωi = χ.ω.rotate) → ChildThrough ωi Y →
        ChildThrough ω0 Y := by
      intro ωi hωim hch
      obtain ⟨hli, hpi, hwi, hsi, hspi⟩ := info ωi hωim
      have capsi := through_inner_caps hω0 hq0 hD hD2 hH hwhole hli hpi hY hh hch
      have hEic : IsConnectedSkew ωi.E := hli.1.1
      have hprof := pure_cell_profile_eq_of_directed_prefix hE0c hEic (by rw [hs0, hsi])
        (by omega) (fun k hk => (caps0 k hk).trans (capsi k hk).symm)
      obtain ⟨δ, hδ⟩ := eq_translate_of_cellProfile_eq hEic hE0c hprof.symm
      exact childThrough_transfer hl0 hli (by rw [hpi, hp0]) hδ hch
    rcases hth with h | h
    · exact hgo χ.ω (Or.inl rfl) h
    · exact hgo χ.ω.rotate (Or.inr rfl) h

end SkewRestorationBash
