/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsPackedExit
import SkewRestorationClock.PackedOrbitConsumer

/-!
# Every interior component of a connected diagram is a placed block

The interior of a connected diagram has height at least two on each diagonal of a component, and
a square cut forces height one.  So no cut lies just after the start of a component, a placed
block crosses that position, and the component it determines meets the given one on a diagonal,
hence equals it.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (rowPos colPos)

/-- No square cut lies just after the first position of an interior component. -/
theorem cells_not_cut_at_component {D : Diagram} (hD : IsConnectedSkew D) {Y : Diagram}
    (hY : Y ∈ edgeComponents (interior D)) :
    ¬ HasSquareCutBefore (rowPos (chartBeta D)) (colPos (chartBeta D))
      ((minContent Y - minContent D).toNat + 1) := by
  intro hcut
  have hI : IsSkew (interior D) := CornerGluing.IsSkew.interior hD.1
  have hYc := isConnectedSkew_component hI hY
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hY))
  have hxI : x ∈ interior D := component_subset hY hx
  have hxD : x ∈ D := (Finset.mem_filter.mp hxI).1
  have hmin : minContent D ≤ minContent Y := by
    rw [← hxc]
    exact minContent_le (Finset.mem_image.mpr ⟨x, hxD, rfl⟩)
  have hmax : minContent Y ≤ maxContent D := by
    rw [← hxc]
    exact le_maxContent (Finset.mem_image.mpr ⟨x, hxD, rfl⟩)
  set c := (minContent Y - minContent D).toNat with hcdef
  have hcZ : (c : ℤ) = minContent Y - minContent D := Int.toNat_of_nonneg (by omega)
  have hspan := span_eq_of_isConnectedSkew hD
  have hcs : c < span D := by omega
  have h2 := SkewRibbonPeriod.height_ge_two_of_interior hxI
  have hP : (cellProfile D).2.xi 0 = (span D : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).symm
  have hlab := SkewRibbonPeriod.height_eq_labels hD hcs
  have hcut' : ∀ i : Fin (cellProfile D).1, (cellProfile D).2.xi i.succ ≤ (c : ℤ) ↔
      (cellProfile D).2.zeta i.castSucc ≤ (c : ℤ) := by
    intro i
    have h := hcut i
    have hr := SkewCoframeRigidity.Coframe.rowPos_cast (chartBeta D) i
    have hc := SkewCoframeRigidity.Coframe.colPos_cast (chartBeta D) i
    change (rowPos (chartBeta D) i : ℤ) =
      (cellProfile D).2.xi i.succ - (cellProfile D).2.zeta (Fin.last _) at hr
    change (colPos (chartBeta D) i : ℤ) =
      (cellProfile D).2.zeta i.castSucc - (cellProfile D).2.zeta (Fin.last _) at hc
    rw [(cellProfile D).2.zeta_last, sub_zero] at hr hc
    omega
  have h1 := SkewRibbonPeriod.height_one_of_cut (cellProfile D).2 (c := (c : ℤ)) (by omega)
    (by omega) hcut'
  have hh : SkewGluing.height D (minContent D + (c : ℤ)) = 1 := by
    rw [show minContent D + (c : ℤ) = minContent D + ((c : ℕ) : ℤ) from rfl]
    have := hlab
    simpa [h1] using this
  have : content x = minContent D + (c : ℤ) := by omega
  rw [this] at h2
  omega

/-- A not-cut at `L` is crossed by a placed block.  (Reproved from
`proper_flag_in_canonical_block`; the original in `LeastCrossing.lean` is private.) -/
theorem cells_crossing_of_not_cut {n : ℕ} {D : SkewCofactorIndependence.BetaDiagram (n + 1)}
    (hD : D.Connected) (hDn : SkewCoframeRigidity.IsNorm D) {L : ℕ}
    (h : ¬ HasSquareCutBefore (rowPos D) (colPos D) L) :
    ∃ q t, q < L ∧ L ≤ t ∧ PlacedPositiveComponent D q t := by
  classical
  have hmatched (i : Fin n) : colPos D i ≤ rowPos D i := by
    have hc := hD.2 i.castSucc (by simp)
    have h1 := SkewCoframeRigidity.Coframe.rowPos_cast D i
    have h2 := SkewCoframeRigidity.Coframe.colPos_cast D i
    change D.col i.castSucc ≤ D.row i.succ at hc
    omega
  have hf : ∃ i : Fin n, colPos D i < L ∧ L ≤ rowPos D i := by
    by_contra hno
    apply h
    intro i
    have hw := hmatched i
    refine ⟨fun hi => lt_of_le_of_lt hw hi, fun hi => ?_⟩
    by_contra hrow
    exact hno ⟨i, hi, not_lt.mp hrow⟩
  obtain ⟨i, hic, hir⟩ := hf
  rcases proper_flag_in_canonical_block hD hDn i with ⟨hu, _⟩ | ⟨q, t, hB, hq, ht⟩
  · omega
  · exact ⟨q, t, hq.trans_lt hic, hir.trans ht, hB⟩

/-- Every interior component of a connected diagram is a placed block of its proper beta
diagram, at its offset from the first content. -/
theorem cells_component_placed {D : Diagram} (hD : IsConnectedSkew D) {Y : Diagram}
    (hY : Y ∈ edgeComponents (interior D)) :
    PlacedPositiveComponent (chartBeta D) (minContent Y - minContent D).toNat
      ((minContent Y - minContent D).toNat + span Y) := by
  have hI : IsSkew (interior D) := CornerGluing.IsSkew.interior hD.1
  have hYc := isConnectedSkew_component hI hY
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hY))
  have hxD : x ∈ D := (Finset.mem_filter.mp (component_subset hY hx)).1
  have hmin : minContent D ≤ minContent Y := by
    rw [← hxc]
    exact minContent_le (Finset.mem_image.mpr ⟨x, hxD, rfl⟩)
  set c := (minContent Y - minContent D).toNat with hcdef
  have hcZ : (c : ℤ) = minContent Y - minContent D := Int.toNat_of_nonneg (by omega)
  have hnc := cells_not_cut_at_component hD hY
  obtain ⟨q, t, hq, ht, hB⟩ := cells_crossing_of_not_cut
    (SkewAreaInduction.profileBetaDiagram_connected (cellProfile D).2)
    (cellProfile D).2.zeta_last hnc
  obtain ⟨m, E, -, -, hS', -⟩ := id hB
  subst hS'
  obtain ⟨Y', hY', hspan', hmin'⟩ := cells_placed_component hD hB
  have hY'c := isConnectedSkew_component hI hY'
  have hcont : minContent D + (c : ℤ) ∈ contents Y' := by
    have hd := (isConnectedSkew_iff_diagonal.mp hY'c).mem_contents_iff
      (k := minContent D + (c : ℤ))
    rw [hd]
    have := span_eq_of_isConnectedSkew hY'c
    omega
  obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hcont
  have hsame : Y = Y' := by
    by_contra hne
    have := Plan.two_le_content_of_components hI hY hY' hne hx hy
    omega
  subst hsame
  have hq' : q = c := by omega
  subst hq'
  rw [hspan']
  exact hB

open scoped Classical in
/-- The high interior components of a diagram with the source's whole inject into its placed
starts. -/
theorem cells_starts_ge {η : MarkedInner} (hη : η.IsLegal) {C D : Diagram}
    (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hD : IsConnectedSkew D) (hwD : cellSchur D = cellSchur (η.compose C)) :
    ((edgeComponents (interior D)).filter (fun Y => η.period.toNat ≤ span Y)).card ≤
      ((Finset.range (span D)).filter (fun q => PlacedPositiveComponent (chartBeta D) q
        (q + (η.period.toNat + η.width)))).card := by
  have hI : IsSkew (interior D) := CornerGluing.IsSkew.interior hD.1
  have hspanE : span η.E = η.period.toNat + η.width := by
    have hc := hη.1.span_eq
    have hp := Int.toNat_of_nonneg hη.period_pos.le
    change (span η.E : ℤ) = η.period + η.width at hc
    omega
  let g : Diagram → ℕ := fun Y => (minContent Y - minContent D).toNat
  have hmem : ∀ Y ∈ (edgeComponents (interior D)).filter (fun Y => η.period.toNat ≤ span Y),
      g Y ∈ (Finset.range (span D)).filter (fun q => PlacedPositiveComponent (chartBeta D) q
        (q + (η.period.toNat + η.width))) := by
    intro Y hY
    obtain ⟨hYm, hYh⟩ := Finset.mem_filter.mp hY
    have hYc := isConnectedSkew_component hI hYm
    have hco := (pure_cell_high_whole_iff hη hC hC₂ hd hD hwD hYm).mp hYh
    have hsp : span Y = η.period.toNat + η.width :=
      (span_eq_of_cellSchur_eq hYc hη.1.1 hco).trans hspanE
    have hP := cells_component_placed hD hYm
    rw [hsp] at hP
    have hlt := cells_placed_lt_span hD hP
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      change (minContent Y - minContent D).toNat < span D
      omega), hP⟩
  refine Finset.card_le_card_of_injOn g hmem ?_
  intro Y hY Y' hY' hg
  obtain ⟨hYm, -⟩ := Finset.mem_filter.mp hY
  obtain ⟨hY'm, -⟩ := Finset.mem_filter.mp hY'
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hYm))
  obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hY'm))
  have hxD : x ∈ D := (Finset.mem_filter.mp (component_subset hYm hx)).1
  have hyD : y ∈ D := (Finset.mem_filter.mp (component_subset hY'm hy)).1
  have hmx : minContent D ≤ minContent Y := by
    rw [← hxc]; exact minContent_le (Finset.mem_image.mpr ⟨x, hxD, rfl⟩)
  have hmy : minContent D ≤ minContent Y' := by
    rw [← hyc]; exact minContent_le (Finset.mem_image.mpr ⟨y, hyD, rfl⟩)
  by_contra hne
  have := Plan.two_le_content_of_components hI hYm hY'm hne hx hy
  change (minContent Y - minContent D).toNat = (minContent Y' - minContent D).toNat at hg
  omega

/-- Every high child of the source and of its half-turn is a placed block: the converse bridge
for the explicit source. -/
theorem cellsSourceStartsLower {η : MarkedInner} (hη : η.IsLegal) {C : Diagram}
    (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C) :
    CellsSourceStartsLower η C := by
  have hF := hη.isConnectedSkew_compose hC
  have hFr := isConnectedSkew_rotate hF
  have hwFr : cellSchur (rotate (η.compose C)) = cellSchur (η.compose C) :=
    cellSchur_rotate _
  refine ⟨?_, ?_⟩
  · have h1 := cells_high_count hη hC hC₂ hd hF rfl
    have h2 := cells_starts_ge hη hC hC₂ hd hF rfl
    omega
  · have h1 := cells_high_count hη hC hC₂ hd hFr hwFr
    have h2 := cells_starts_ge hη hC hC₂ hd hFr hwFr
    omega

/-- A packed pure-cell interior has `M = 2r + 1`. -/
theorem cells_packed_span {D : Diagram} (hpack : PackedPureCellInterior D) :
    span D = 2 * (interior D).card + 1 := by
  classical
  have hd : HasDiscreteInterior D :=
    (hasDiscreteInterior_iff_singleton_components D).mpr hpack.1
  have hdisc : CornerGluing.HasDiscreteInterior D :=
    (hasDiscreteInterior_iff_singleton_components D).mp hd
  have hone (C : Diagram) (hC : C ∈ edgeComponents (interior D)) : span C = 1 := by
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hpack.1 C hC)
    simp [span, contents]
  have hsum : (∑ C ∈ edgeComponents (interior D), (span C : ℤ)) =
      ((edgeComponents (interior D)).card : ℤ) := by
    calc
      _ = ∑ C ∈ edgeComponents (interior D), (1 : ℤ) :=
        Finset.sum_congr rfl fun C hC => by rw [hone C hC, Nat.cast_one]
      _ = _ := by simp
  have h := hpack.2
  rw [hsum] at h
  have hcard : (interior D).card = (edgeComponents (interior D)).card :=
    CornerGluing.MarkedInner.interior_card_eq_component_card hdisc
  omega

/-- **The pure-cell exit at a packed source.**  Under the joint package below the occupied area,
a source-minimal chart whose outer has a packed pure-cell interior has a proper legal chart on
every specified mate. -/
theorem cells_exit_of_packed_source {n : ℕ} (hJ : JointPackage n) {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hn : F.card = n + 1) (hk : hasInteriorTopology χ.D .cells)
    (hpack : PackedPureCellInterior χ.D) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf H := by
  obtain ⟨hproper, -, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hω0⟩ := hproper
  exact cells_exit_of_packed hJ hχ hH hs hn hk (cellsSourceStartsLower hω0 hD hD2 hk.2)
    (cells_packed_span hpack)

end SkewRestorationClock
