/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePhase

/-!
# The high components of the mate are the children of the outer

The mate's high interior components, with multiplicity, have exactly the Schur functions of the
children `η ∘ C` of the components `C` of the outer's interior.  In particular there are `r` of
them, one for each component, and their spans are `span C · p + w`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

open scoped Classical in
/-- The multiplicity of a high child in the interior Schur function of the source counts the
components of the outer with that child. -/
theorem source_child_multiplicity {η : MarkedInner} (hη : η.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) {C0 : Diagram}
    (hC0 : C0 ∈ edgeComponents (interior D)) :
    emultiplicity (cellSchur (η.compose C0)) (cellSchur (interior (η.compose D))) =
      (((edgeComponents (interior D)).filter
        (fun C => cellSchur (η.compose C) = cellSchur (η.compose C0))).card : ℕ∞) := by
  have hI := CornerGluing.IsSkew.interior hD.1
  have hC0c := isConnectedSkew_component hI hC0
  have hcF := hη.isConnectedSkew_compose hD
  have hFI : IsSkew (interior (η.compose D)) := CornerGluing.IsSkew.interior hcF.1
  have hη' := toCornerMark_isLegal hη
  have hper := Int.toNat_of_nonneg hη.period_pos.le
  have hcc0 := hη.isConnectedSkew_compose hC0c
  have hprime : Irreducible (CornerGluing.cellSchur (η.compose C0) hcc0.1) := by
    rw [← cellSchur_eq_corner hcc0]
    exact irreducible_cellSchur_connected hcc0
  have hspan : (toCornerMark η).period ≤
      (SkewCornerDescent.Matrix.polynomialSpan
        (CornerGluing.cellSchur (η.compose C0) hcc0.1) : ℤ) := by
    rw [CornerGluing.polynomialSpan_cellSchur hcc0, toCornerMark_period]
    have hc : (CornerGluing.span (η.compose C0) : ℤ) = (span C0 : ℤ) * η.period + η.widthZ :=
      MarkedInner.span_compose_Z hη hC0c
    have hsp : 1 ≤ span C0 := by have := SkewGluing.span_pos hC0c; omega
    have hw : (0 : ℤ) ≤ η.widthZ := by change (0 : ℤ) ≤ (η.width : ℤ); positivity
    have : η.period ≤ (span C0 : ℤ) * η.period + η.widthZ := by
      have := hη.period_pos
      nlinarith
    omega
  have h := hη'.highSpan_multiplicity_count hD hD2 hprime hspan
  simp only [toCornerMark_compose] at h
  have hL : emultiplicity (cellSchur (η.compose C0)) (cellSchur (interior (η.compose D))) =
      emultiplicity (CornerGluing.cellSchur (η.compose C0) hcc0.1)
        (CornerGluing.cellSchur (CornerGluing.diagramInterior (η.compose D))
          hFI) := by
    rw [cellSchur_eq_corner hcc0, cellSchur_eq_corner_skew hFI]
    rfl
  rw [hL, h]
  rw [Finset.card_filter]
  push_cast
  rw [← Finset.sum_attach (edgeComponents (interior D))
    (fun C => if cellSchur (η.compose C) = cellSchur (η.compose C0) then (1 : ℕ∞) else 0)]
  apply Finset.sum_congr rfl
  intro C _
  have hCc := isConnectedSkew_component hI C.2
  have hccC := hη.isConnectedSkew_compose hCc
  by_cases he : cellSchur (η.compose C.1) = cellSchur (η.compose C0)
  · have : Associated (CornerGluing.cellSchur (η.compose C0) hcc0.1)
        (CornerGluing.cellSchur (η.compose C.1) hccC.1) := by
      rw [← cellSchur_eq_corner hcc0, ← cellSchur_eq_corner hccC, he]
    rw [if_pos he, if_pos this]
  · have : ¬ Associated (CornerGluing.cellSchur (η.compose C0) hcc0.1)
        (CornerGluing.cellSchur (η.compose C.1) hccC.1) := by
      intro hass
      apply he
      have := CornerGluing.cellSchur_eq_of_associated _ _ hass.symm
      rw [cellSchur_eq_corner hccC, cellSchur_eq_corner hcc0]
      exact this
    rw [if_neg he, if_neg this]

open scoped Classical in
theorem count_map_filter_eq (X : Finset Diagram) (f : Diagram → Lambda) (g : Lambda) :
    Multiset.count g (X.val.map f) = (X.filter (fun a => f a = g)).card := by
  rw [Multiset.count_map, ← Finset.card_val, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr (fun a _ => eq_comm)

open scoped Classical in
/-- The Schur functions of the mate's high interior components are those of the children of the
outer's components, with multiplicity. -/
theorem mate_high_schurs_eq {η : MarkedInner} (hη : η.IsLegal) {D H : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) :
    ((edgeComponents (interior H)).filter (fun Y => η.period.toNat ≤ span Y)).val.map cellSchur =
      (edgeComponents (interior D)).val.map (fun C => cellSchur (η.compose C)) := by
  have hI := CornerGluing.IsSkew.interior hD.1
  have hHI := CornerGluing.IsSkew.interior hH.1
  have hcF := hη.isConnectedSkew_compose hD
  ext g
  rw [count_map_filter_eq, count_map_filter_eq]
  by_cases hex : ∃ C ∈ edgeComponents (interior D), cellSchur (η.compose C) = g
  · obtain ⟨C0, hC0, rfl⟩ := hex
    have hC0c := isConnectedSkew_component hI hC0
    have hcc0 := hη.isConnectedSkew_compose hC0c
    have hhigh : η.period.toNat ≤ span (η.compose C0) := by
      have hper := Int.toNat_of_nonneg hη.period_pos.le
      have hc : (span (η.compose C0) : ℤ) = (span C0 : ℤ) * η.period + η.widthZ :=
        MarkedInner.span_compose_Z hη hC0c
      have hsp : 1 ≤ span C0 := by have := SkewGluing.span_pos hC0c; omega
      have hw : (0 : ℤ) ≤ η.widthZ := by change (0 : ℤ) ≤ (η.width : ℤ); positivity
      have : η.period ≤ (span C0 : ℤ) * η.period + η.widthZ := by
        have := hη.period_pos
        nlinarith
      omega
    have hset : ((edgeComponents (interior H)).filter (fun Y => η.period.toNat ≤ span Y)).filter
        (fun Y => cellSchur Y = cellSchur (η.compose C0)) =
        (edgeComponents (interior H)).filter (fun Y => cellSchur Y = cellSchur (η.compose C0)) := by
      ext Y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, -⟩, b⟩
        exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        have hYc := isConnectedSkew_component hHI a
        have := span_eq_of_cellSchur_eq hYc hcc0 b
        exact ⟨⟨a, by omega⟩, b⟩
    rw [hset]
    have e1 := interior_component_count_eq_emult hH hcc0
    have e2 := source_child_multiplicity hη hD hD2 hC0
    rw [cells_interior_schur_eq hH hcF hwhole] at e1
    exact_mod_cast e1.trans e2
  · push_neg at hex
    have h1 : ((edgeComponents (interior H)).filter (fun Y => η.period.toNat ≤ span Y)).filter
        (fun Y => cellSchur Y = g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro Y hY hg
      obtain ⟨hYm, hhi⟩ := Finset.mem_filter.mp hY
      obtain ⟨Z, hZ, hsch, -⟩ := mate_high_component hη hD hD2 hH hwhole hYm hhi
      exact hex Z hZ (hsch.symm.trans hg)
    have h2 : (edgeComponents (interior D)).filter (fun C => cellSchur (η.compose C) = g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro C hC hg
      exact hex C hC hg
    rw [h1, h2]

open scoped Classical in
/-- The mate has one high interior component for each component of the outer's interior. -/
theorem mate_high_count {η : MarkedInner} (hη : η.IsLegal) {D H : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) :
    ((edgeComponents (interior H)).filter (fun Y => η.period.toNat ≤ span Y)).card =
      (edgeComponents (interior D)).card := by
  have h := congrArg Multiset.card (mate_high_schurs_eq hη hD hD2 hH hwhole)
  simpa only [Multiset.card_map, Finset.card_val] using h

open scoped Classical in
/-- The spans of the mate's high interior components are `t_i p + w` for the spans `t_i` of the
outer's components, with multiplicity. -/
theorem mate_high_spans_eq {η : MarkedInner} (hη : η.IsLegal) {D H : Diagram}
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ D.card) (hH : IsConnectedSkew H)
    (hwhole : cellSchur H = cellSchur (η.compose D)) :
    ((edgeComponents (interior H)).filter (fun Y => η.period.toNat ≤ span Y)).val.map span =
      (edgeComponents (interior D)).val.map (fun C => span C * η.period.toNat + η.width) := by
  have hI := CornerGluing.IsSkew.interior hD.1
  have hHI := CornerGluing.IsSkew.interior hH.1
  have hm := mate_high_schurs_eq hη hD hD2 hH hwhole
  have hrel : Multiset.Rel (fun a b => cellSchur a = cellSchur (η.compose b))
      ((edgeComponents (interior H)).filter (fun Y => η.period.toNat ≤ span Y)).val
      (edgeComponents (interior D)).val := by
    have h0 : Multiset.Rel (fun x y : Lambda => x = y)
        (((edgeComponents (interior H)).filter (fun Y => η.period.toNat ≤ span Y)).val.map
          cellSchur)
        ((edgeComponents (interior D)).val.map (fun C => cellSchur (η.compose C))) := by
      rw [hm]
      exact Multiset.rel_eq.mpr rfl
    exact (Multiset.rel_map (f := cellSchur) (g := fun C => cellSchur (η.compose C))).mp h0
  have hrel2 : Multiset.Rel (fun a b => span a = span b * η.period.toNat + η.width)
      ((edgeComponents (interior H)).filter (fun Y => η.period.toNat ≤ span Y)).val
      (edgeComponents (interior D)).val := by
    refine hrel.mono fun a ha b hb hab => ?_
    have haf := Finset.mem_def.mpr ha
    have hbf := Finset.mem_def.mpr hb
    have hYm := (Finset.mem_filter.mp haf).1
    have hhi := (Finset.mem_filter.mp haf).2
    obtain ⟨Z, hZ, hsch, hsp⟩ := mate_high_component hη hD hD2 hH hwhole hYm hhi
    have hZc := isConnectedSkew_component hI hZ
    have hbc := isConnectedSkew_component hI hbf
    have hq : cellSchur (η.compose Z) = cellSchur (η.compose b) := hsch.symm.trans hab
    have hcz := hη.isConnectedSkew_compose hZc
    have hcb := hη.isConnectedSkew_compose hbc
    have h1 := span_eq_of_cellSchur_eq hcz hcb hq
    have hcz' : (span (η.compose Z) : ℤ) = (span Z : ℤ) * η.period + η.widthZ :=
      MarkedInner.span_compose_Z hη hZc
    have hcb' : (span (η.compose b) : ℤ) = (span b : ℤ) * η.period + η.widthZ :=
      MarkedInner.span_compose_Z hη hbc
    have hper := Int.toNat_of_nonneg hη.period_pos.le
    have : (span a : ℤ) = ((span b * η.period.toNat + η.width : ℕ) : ℤ) := by
      have e1 : (span a : ℤ) = (span Z : ℤ) * η.period + η.widthZ := by
        rw [hsp]; push_cast; rw [hper]; rfl
      push_cast
      rw [hper]
      change (span a : ℤ) = (span b : ℤ) * η.period + η.widthZ
      rw [e1, ← hcb', ← hcz']
      exact_mod_cast h1
    exact_mod_cast this
  have h1 := (Multiset.rel_map (f := span)
    (g := fun C => span C * η.period.toNat + η.width)).mpr hrel2
  exact Multiset.rel_eq.mp h1

end SkewRestorationBash
