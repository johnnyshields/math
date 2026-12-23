/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.ChildKeys

/-!
# The four source-interior cases

Formalizes the topology split in `rs:inventory`. The inventory consists of actual edge
components of the occupied southeast interior, not Schur functions modulo equality.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

/-- The occupied southeast interior is empty exactly when its component inventory is empty. -/
theorem interior_components_eq_empty_iff (D : Diagram) :
    edgeComponents (interior D) = ∅ ↔ interior D = ∅ := by
  constructor
  · intro h
    simpa [h] using (biUnion_edgeComponents (D := interior D)).symm
  · intro h
    rw [h, edgeComponents_empty]

/-- A skew interior with exactly one component is itself connected. -/
theorem interior_components_card_eq_one_iff {D : Diagram} (hD : IsSkew D) :
    (edgeComponents (interior D)).card = 1 ↔ IsConnectedSkew (interior D) := by
  constructor
  · intro h
    obtain ⟨C, hC⟩ := Finset.card_eq_one.mp h
    have hm : C ∈ edgeComponents (interior D) := by simp [hC]
    have he : interior D = C := by
      simpa [hC] using (biUnion_edgeComponents (D := interior D)).symm
    rw [he]
    exact isConnectedSkew_component (CornerGluing.IsSkew.interior hD) hm
  · intro h
    rw [edgeComponents_eq_singleton h.2, Finset.card_singleton]

/-- Discreteness says that every actual component is a cell. As usual this allows an empty
interior; the cell-only branch of the partition separately requires nonemptiness. -/
theorem hasDiscreteInterior_iff_singleton_components (D : Diagram) :
    HasDiscreteInterior D ↔ ∀ C ∈ edgeComponents (interior D), C.card = 1 := by
  classical
  constructor
  · intro hd C hC
    obtain ⟨x, hx⟩ := component_nonempty hC
    have hs := singleton_mem_edgeComponents_of_discrete hd (component_subset hC hx)
    have he : C = {x} := (component_eq_of_mem hC hx).trans
      (component_eq_of_mem hs (z := x) (by simp)).symm
    simp [he]
  · intro h
    by_contra hn
    obtain ⟨C, hC, hlarge⟩ := exists_component_two_le_card_of_not_discrete hn
    have hone := h C hC
    omega

/-- The geometric span of each actual connected component is the largest generator index of
its Schur function. -/
theorem interior_component_generator_span {D C : Diagram} (hD : IsSkew D)
    (hC : C ∈ edgeComponents (interior D)) :
    SkewCornerDescent.Matrix.polynomialSpan (cellSchur C) = span C := by
  have hconn := isConnectedSkew_component (CornerGluing.IsSkew.interior hD) hC
  rw [SkewRibbonPeriod.cellSchur_eq_corner hconn, CornerGluing.polynomialSpan_cellSchur hconn]
  rfl

/-- An actual interior component has generator span one exactly when it is a cell. -/
theorem interior_component_generator_span_eq_one_iff {D C : Diagram} (hD : IsSkew D)
    (hC : C ∈ edgeComponents (interior D)) :
    SkewCornerDescent.Matrix.polynomialSpan (cellSchur C) = 1 ↔ C.card = 1 := by
  rw [interior_component_generator_span hD hC]
  constructor
  · intro hs
    have hc := isConnectedSkew_component (CornerGluing.IsSkew.interior hD) hC
    have hpos := Finset.card_pos.mpr (component_nonempty hC)
    by_contra hne
    have hlarge := two_le_span_of_two_le_card hc (show 2 ≤ C.card by omega)
    omega
  · intro hc
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hc
    simp [span, contents]

/-- The four possible topologies of the positive occupied source interior. -/
inductive InteriorTopology where
  | empty
  | cells
  | singleNoncell
  | multipleNoncell

/-- The literal geometric conditions for the four source cases in `rs:inventory`. -/
def hasInteriorTopology (D : Diagram) : InteriorTopology → Prop
  | .empty => interior D = ∅
  | .cells => (interior D).Nonempty ∧ HasDiscreteInterior D
  | .singleNoncell => IsConnectedSkew (interior D) ∧ 2 ≤ (interior D).card
  | .multipleNoncell =>
    2 ≤ (edgeComponents (interior D)).card ∧
      ∃ C ∈ edgeComponents (interior D), 2 ≤ C.card

/-- Exactly one of the four source cases holds, with multiplicity counted by distinct actual
component cell sets, not by distinct whole primes. -/
theorem existsUnique_interior_topology {D : Diagram} (hD : IsSkew D) :
    ∃! k, hasInteriorTopology D k := by
  classical
  by_cases he : interior D = ∅
  · refine ⟨.empty, he, ?_⟩
    intro k hk
    cases k with
    | empty => rfl
    | cells =>
      have hn : (interior D).Nonempty := hk.1
      simp [he] at hn
    | singleNoncell =>
      have hn : 2 ≤ (interior D).card := hk.2
      simp [he] at hn
    | multipleNoncell =>
      have hn : 2 ≤ (edgeComponents (interior D)).card := hk.1
      simp [he, edgeComponents_empty] at hn
  by_cases hd : HasDiscreteInterior D
  · refine ⟨.cells, ⟨Finset.nonempty_iff_ne_empty.mpr he, hd⟩, ?_⟩
    have hcells := (hasDiscreteInterior_iff_singleton_components D).mp hd
    intro k hk
    cases k with
    | empty => exact (he hk).elim
    | cells => rfl
    | singleNoncell =>
      have hi : IsConnectedSkew (interior D) := hk.1
      have hm : interior D ∈ edgeComponents (interior D) := by
        rw [edgeComponents_eq_singleton hi.2]
        simp
      have hone := hcells _ hm
      have hlarge : 2 ≤ (interior D).card := hk.2
      omega
    | multipleNoncell =>
      obtain ⟨C, hC, hlarge⟩ := hk.2
      have hone := hcells C hC
      omega
  obtain ⟨C, hC, hlarge⟩ := exists_component_two_le_card_of_not_discrete hd
  have hcount := interior_components_card_eq_one_iff hD
  by_cases hone : (edgeComponents (interior D)).card = 1
  · have hi := hcount.mp hone
    have heC : C = interior D := by
      simpa only [edgeComponents_eq_singleton hi.2, Finset.mem_singleton] using hC
    have hlargeI : 2 ≤ (interior D).card := by simpa only [heC] using hlarge
    refine ⟨.singleNoncell, ⟨hi, hlargeI⟩, ?_⟩
    intro k hk
    cases k with
    | empty => exact (he hk).elim
    | cells => exact (hd hk.2).elim
    | singleNoncell => rfl
    | multipleNoncell =>
      have htwo : 2 ≤ (edgeComponents (interior D)).card := hk.1
      omega
  have hpos : 0 < (edgeComponents (interior D)).card := Finset.card_pos.mpr ⟨C, hC⟩
  refine ⟨.multipleNoncell, ⟨by omega, C, hC, hlarge⟩, ?_⟩
  intro k hk
  cases k with
  | empty => exact (he hk).elim
  | cells => exact (hd hk.2).elim
  | singleNoncell => exact (hone (hcount.mpr hk.1)).elim
  | multipleNoncell => rfl

/-- The occupied southeast interior accounts for the area beyond one cell per content. -/
theorem interior_card_eq_card_sub_span {D : Diagram} (hD : IsSkew D) :
    (interior D).card = D.card - span D := by
  have h := SkewGluing.Plan.card_eq_span_add_countSE hD
  have he : (interior D).card = SkewGluing.Plan.countSE D := rfl
  omega

/-- A composed component of the actual outer interior has smaller occupied area than the
specified source of the given proper chart. No area bound is inferred from span alone. -/
theorem interior_child_card_lt_of_chart {F C : Diagram} {χ : Chart}
    (hproper : χ.IsProperLegal) (hchart : χ.IsChartOf F)
    (hC : C ∈ edgeComponents (interior χ.D)) : (χ.ω.compose C).card < F.card := by
  have hd := (SkewRibbonPeriod.toCornerMark_isLegal hproper.2.2.2).child_card_descent
    hproper.1 hproper.2.1 hC
  rw [SkewRibbonPeriod.toCornerMark_compose, SkewRibbonPeriod.toCornerMark_compose] at hd
  obtain ⟨v, hF⟩ := hchart
  rw [hF, SkewRibbonPeriod.card_translate']
  exact hd

/-- A noncell source child inherits the actual original minimum and has strict occupied area.
The cardinality gate makes the induced chart proper; no such chart is asserted for a cell. -/
theorem noncell_interior_child_source_minimal {F C : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hnl : ¬ LineInner χ.ω)
    (hC : C ∈ edgeComponents (interior χ.D)) (hcard : 2 ≤ C.card) :
    (⟨C, χ.ω⟩ : Chart).IsSourceMinimal (χ.ω.compose C) ∧ (χ.ω.compose C).card < F.card := by
  have hconn := isConnectedSkew_component (CornerGluing.IsSkew.interior hχ.1.1.1) hC
  have hparent : χ.IsSourceMinimal χ.parent := by
    obtain ⟨v, hv⟩ := hχ.2.1
    exact (Chart.isSourceMinimal_translate_iff χ χ.parent v).mp (hv ▸ hχ)
  exact ⟨hparent.outer_independent hnl hconn hcard,
    interior_child_card_lt_of_chart hχ.1 hχ.2.1 hC⟩

end SkewRestorationBash
