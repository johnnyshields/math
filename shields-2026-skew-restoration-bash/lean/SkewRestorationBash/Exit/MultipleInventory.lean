/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsPackedCount
import SkewRestorationBash.Exit.MultipleBandWords
import SkewRestorationBash.PureCellSynchronization
import SkewRestorationBash.Exit.CellsSourceStarts

/-!
# The interior components of Schur-equal diagrams

Two connected diagrams with the same Schur function have the same multiset of component Schur
functions in their interiors.  The interior Schur function is the product of the component Schur
functions, each irreducible, so unique factorization matches the components with multiplicity.
This is the inventory of the mate's components from the source's (`a22repeatpacket:maximal`
at the level of whole interiors).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod

open scoped Classical in
/-- The number of interior components with the Schur function of a connected `Z` is its
multiplicity in the interior Schur function. -/
theorem interior_component_count_eq_emult {X Z : Diagram} (hX : IsConnectedSkew X)
    (hZ : IsConnectedSkew Z) :
    (((edgeComponents (interior X)).filter (fun Y => cellSchur Y = cellSchur Z)).card : ℕ∞) =
      emultiplicity (cellSchur Z) (cellSchur (interior X)) := by
  let A := edgeComponents (interior X)
  let g := cellSchur Z
  have hg : Irreducible g := irreducible_cellSchur_connected hZ
  have hXI : IsSkew (interior X) := CornerGluing.IsSkew.interior hX.1
  have hprod : cellSchur (interior X) = ∏ Y ∈ A, cellSchur Y := by
    rw [SkewGluing.cellSchur_eq_prod hXI]
    apply Finset.prod_congr rfl
    intro Y hY
    exact (cellSchur_of_isConnectedSkew (isConnectedSkew_component hXI hY)).symm
  have hterm (Y : Diagram) (hY : Y ∈ A) :
      emultiplicity g (cellSchur Y) = if cellSchur Y = g then 1 else 0 := by
    have hYc := isConnectedSkew_component hXI hY
    by_cases h : cellSchur Y = g
    · rw [ite_eq_left h, ← h]
      simpa only [pow_one, Nat.cast_one] using
        emultiplicity_pow_self_of_prime (irreducible_cellSchur_connected hYc).prime 1
    · rw [ite_eq_right h]
      apply emultiplicity_eq_zero.mpr
      intro hdiv
      have hass := hg.associated_of_dvd (irreducible_cellSchur_connected hYc) hdiv
      change Associated (cellSchur Z) (cellSchur Y) at hass
      rw [cellSchur_eq_corner hZ, cellSchur_eq_corner hYc] at hass
      have he := CornerGluing.cellSchur_eq_of_associated hZ.1 hYc.1 hass
      apply h
      rw [cellSchur_eq_corner hYc, show g = _ from cellSchur_eq_corner hZ]
      exact he.symm
  rw [hprod, Finset.emultiplicity_prod hg.prime]
  rw [show (∑ Y ∈ A, emultiplicity g (cellSchur Y)) =
      (∑ Y ∈ A, if cellSchur Y = g then (1 : ℕ∞) else 0) from Finset.sum_congr rfl hterm,
    Finset.sum_boole]

open scoped Classical in
/-- Schur-equal connected diagrams have the same multiset of interior component Schur
functions. -/
theorem interior_component_schurs_eq {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (h : cellSchur F = cellSchur H) :
    (edgeComponents (interior F)).val.map cellSchur =
      (edgeComponents (interior H)).val.map cellSchur := by
  have hI := cells_interior_schur_eq hF hH h
  have hFI : IsSkew (interior F) := CornerGluing.IsSkew.interior hF.1
  have hHI : IsSkew (interior H) := CornerGluing.IsSkew.interior hH.1
  ext g
  by_cases hex : ∃ Z, (Z ∈ edgeComponents (interior F) ∨ Z ∈ edgeComponents (interior H)) ∧
      cellSchur Z = g
  · obtain ⟨Z, hZm, rfl⟩ := hex
    have hZc : IsConnectedSkew Z := by
      rcases hZm with hz | hz
      · exact isConnectedSkew_component hFI hz
      · exact isConnectedSkew_component hHI hz
    have e1 := interior_component_count_eq_emult hF hZc
    have e2 := interior_component_count_eq_emult hH hZc
    rw [hI] at e1
    have e3 : ((edgeComponents (interior F)).filter (fun Y => cellSchur Y = cellSchur Z)).card =
        ((edgeComponents (interior H)).filter (fun Y => cellSchur Y = cellSchur Z)).card := by
      exact_mod_cast e1.trans e2.symm
    have key : ∀ X : Finset Diagram, Multiset.count (cellSchur Z) (X.val.map cellSchur) =
        (X.filter (fun a => cellSchur a = cellSchur Z)).card := by
      intro X
      rw [Multiset.count_map, ← Finset.card_val, Finset.filter_val]
      congr 1
      exact Multiset.filter_congr (fun a _ => eq_comm)
    rw [key, key, e3]
  · push_neg at hex
    rw [Multiset.count_eq_zero.mpr, Multiset.count_eq_zero.mpr]
    · intro hm
      obtain ⟨Y, hY, hYg⟩ := Multiset.mem_map.mp hm
      exact hex Y (Or.inr hY) hYg
    · intro hm
      obtain ⟨Y, hY, hYg⟩ := Multiset.mem_map.mp hm
      exact hex Y (Or.inl hY) hYg

open scoped Classical in
/-- Schur-equal connected diagrams have the same multiset of interior component spans. -/
theorem interior_component_spans_eq {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (h : cellSchur F = cellSchur H) :
    (edgeComponents (interior F)).val.map span = (edgeComponents (interior H)).val.map span := by
  have hFI : IsSkew (interior F) := CornerGluing.IsSkew.interior hF.1
  have hHI : IsSkew (interior H) := CornerGluing.IsSkew.interior hH.1
  have hm := interior_component_schurs_eq hF hH h
  have hrel : Multiset.Rel (fun a b => cellSchur a = cellSchur b)
      (edgeComponents (interior F)).val (edgeComponents (interior H)).val := by
    rw [← Multiset.rel_map (f := cellSchur) (g := cellSchur)]
    rw [hm]
    exact Multiset.rel_eq.mpr rfl
  have hrel2 : Multiset.Rel (fun a b => span a = span b)
      (edgeComponents (interior F)).val (edgeComponents (interior H)).val := by
    refine hrel.mono fun a ha b hb hab => ?_
    have hac := isConnectedSkew_component hFI (Finset.mem_def.mpr ha)
    have hbc := isConnectedSkew_component hHI (Finset.mem_def.mpr hb)
    exact span_eq_of_cellSchur_eq hac hbc hab
  have := Multiset.rel_map (f := span) (g := span) |>.mpr hrel2
  exact Multiset.rel_eq.mp this

open SkewCoframeRigidity.Coframe in
/-- A high interior component of a connected diagram with the source's whole is the whole of a
child of the source: its Schur function is that of the inner composed with a component of the
outer's interior, and its span is `t p + w` with `t` the span of that component. -/
theorem mate_high_component {η : MarkedInner} (hη : η.IsLegal) {D H Y : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hY : Y ∈ edgeComponents (interior H)) (hh : η.period.toNat ≤ span Y) :
    ∃ Z ∈ edgeComponents (interior D), cellSchur Y = cellSchur (η.compose Z) ∧
      span Y = span Z * η.period.toNat + η.width := by
  have hI := CornerGluing.IsSkew.interior hH.1
  have hcY := isConnectedSkew_component hI hY
  have hcF := hη.isConnectedSkew_compose hD
  have hper := Int.toNat_of_nonneg hη.period_pos.le
  let hη' := toCornerMark_isLegal hη
  have hspan : (toCornerMark η).period ≤
      (SkewCornerDescent.Matrix.polynomialSpan (CornerGluing.cellSchur Y hcY.1) : ℤ) := by
    rw [CornerGluing.polynomialSpan_cellSchur hcY, toCornerMark_period, ← hper]
    exact_mod_cast hh
  have hdiv := component_dvd_cellSchur hI hY
  rw [cellSchur_eq_corner hcY, cellSchur_eq_corner_skew hI,
    interiorSchur_eq_of_cellSchur_eq hH hcF hwhole] at hdiv
  have hdiv' : CornerGluing.cellSchur Y hcY.1 ∣
      CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMark η).compose D))
        (hη'.connected_compose hD).1.interior := by
    simpa only [toCornerMark_compose] using hdiv
  have hprime : Irreducible (CornerGluing.cellSchur Y hcY.1) := by
    rw [← cellSchur_eq_corner hcY]
    exact irreducible_cellSchur_connected hcY
  obtain ⟨Z, hZ⟩ := (hη'.highSpan_factor_iff hD hD2 hprime hspan).mp hdiv'
  have hZmem : Z.val ∈ edgeComponents (interior D) := Z.property
  have hZc := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hZmem
  have hass : Associated (CornerGluing.cellSchur Y hcY.1)
      (CornerGluing.cellSchur (η.compose Z.val) (hη.isConnectedSkew_compose hZc).1) := by
    simpa only [toCornerMark_compose] using hZ
  have hsch : cellSchur Y = cellSchur (η.compose Z.val) := by
    rw [cellSchur_eq_corner hcY, cellSchur_eq_corner (hη.isConnectedSkew_compose hZc)]
    exact CornerGluing.cellSchur_eq_of_associated _ _ hass
  refine ⟨Z.val, hZmem, hsch, ?_⟩
  have hs := span_eq_of_cellSchur_eq hcY (hη.isConnectedSkew_compose hZc) hsch
  have hc := MarkedInner.span_compose_Z hη hZc
  have hw : η.widthZ = (η.width : ℤ) := rfl
  have : (span Y : ℤ) = ((span Z.val * η.period.toNat + η.width : ℕ) : ℤ) := by
    push_cast
    rw [hs, hc, hw, hper]
  exact_mod_cast this

/-- Every high interior component of the mate is a placed block of its proper beta diagram, of
length `t p + w` with `t` the span of a component of the outer's interior. -/
theorem mate_high_component_placed {η : MarkedInner} (hη : η.IsLegal) {D H Y : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D))
    (hY : Y ∈ edgeComponents (interior H)) (hh : η.period.toNat ≤ span Y) :
    ∃ Z ∈ edgeComponents (interior D),
      PlacedPositiveComponent (chartBeta H) (minContent Y - minContent H).toNat
        ((minContent Y - minContent H).toNat + (span Z * η.period.toNat + η.width)) := by
  obtain ⟨Z, hZ, -, hsp⟩ := mate_high_component hη hD hD2 hH hwhole hY hh
  refine ⟨Z, hZ, ?_⟩
  have := cells_component_placed hH hY
  rwa [hsp] at this

end SkewRestorationBash
