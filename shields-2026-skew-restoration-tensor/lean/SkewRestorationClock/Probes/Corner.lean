/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/Corner.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Probes.Cases
import SkewRestorationClock.Probes.CornerCompanion

/-!
# `lem:probes`, a component of `D⁻` of span at least two

Formalizes `shields-2026-skew-restoration-clock.tex`, «Smaller comparisons with both charts
given» (`sec:probes`, `lem:probes`): "If `D⁻` has a component of span `l ≥ 2`, use corner transport
on both charts.  The prime of span `lp+w` has an actual companion of that span on the other side.
Both are proper substituted components with their original marks and have equal area at most
`n-N`."

* `southeastInterior_eq`: the interior of the two gluing libraries agree.
* `area_compose_lt`: the area of `ω ∘ D₁` is smaller than that of `ω ∘ D` for a connected
  `D₁ ⊆ D` with fewer cells.
* `lemProbesCorner`: the statement `LemProbesCorner`.
-/

namespace SkewRestorationClock

open SkewGluing

theorem southeastInterior_eq (D : Diagram) :
    southeastInterior D = CornerGluing.diagramInterior D := rfl

/-- The area of `ω ∘ D₁` is smaller than that of `ω ∘ D` for connected `D₁ ⊆ D` with fewer
cells. -/
theorem area_compose_lt {ω : MarkedInner} (hω : ω.IsLegal) {D D₁ : Diagram}
    (hD : IsConnectedSkew D) (hD₁ : IsConnectedSkew D₁) (hsub : D₁ ⊆ D)
    (hcard : D₁.card < D.card) : (ω.compose D₁).card < (ω.compose D).card := by
  rw [SkewMarkedFactor.readout_compose_area hω.readoutLegal hD,
    SkewMarkedFactor.readout_compose_area hω.readoutLegal hD₁]
  have h1 : numRows D₁ ≤ numRows D := Finset.card_le_card (Finset.image_subset_image hsub)
  have h2 : numCols D₁ ≤ numCols D :=
    Finset.card_le_card (Finset.image_subset_image (Finset.image_subset_image hsub))
  have h3 : span D₁ ≤ span D := Finset.card_le_card (Finset.image_subset_image hsub)
  have h4 : 0 < ω.period.toNat := by
    have := (hω : ω.IsLegal).period_pos
    omega
  have h5 := Nat.mul_lt_mul_of_pos_left hcard h4
  have h6 := Nat.mul_le_mul_left ω.W.card h1
  have h7 := Nat.mul_le_mul_left (Plan.hatMarkFin ω).card h2
  have h8 := Nat.mul_le_mul_left (Plan.hatMiddleFin ω).card h3
  omega

/-- **`lem:probes`, a component of `D⁻` of span at least two.** -/
theorem lemProbesCorner : LemProbesCorner := by
  intro p χ χ' hpair _ _ hI
  obtain ⟨hχ, hχ', hsch⟩ := hpair
  simp only [DiscreteInterior, not_forall, not_not] at hI
  obtain ⟨x, hx, y, hy, hadj⟩ := hI
  classical
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hC : IsConnectedSkew χ'.D := hχ'.1.1
  have hDc : CornerGluing.IsConnectedSkew χ.D := hD
  have hxi : x ∈ CornerGluing.diagramInterior χ.D := hx
  have hyi : y ∈ CornerGluing.diagramInterior χ.D := hy
  set D₁ : Diagram := (CornerGluing.diagramInterior χ.D).filter
    fun z => CornerGluing.DiagReach (CornerGluing.diagramInterior χ.D) x z with hD₁def
  have hD₁ : D₁ ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior χ.D) :=
    CornerGluing.mem_edgeComponents.mpr ⟨x, hxi, rfl⟩
  have hxD₁ : x ∈ D₁ := Finset.mem_filter.mpr ⟨hxi, Relation.ReflTransGen.refl⟩
  have hyD₁ : y ∈ D₁ := Finset.mem_filter.mpr ⟨hyi, Relation.ReflTransGen.single ⟨hxi, hyi, hadj⟩⟩
  have hxy : x ≠ y := by
    rintro rfl
    have : |x.1 - x.1| + |x.2 - x.2| = 1 := hadj
    simp at this
  have hD₁c : IsConnectedSkew D₁ :=
    CornerGluing.isConnectedSkew_component hDc.1.interior hD₁
  have hD₁card : 2 ≤ D₁.card := Finset.one_lt_card.mpr ⟨x, hxD₁, y, hyD₁, hxy⟩
  have hD₁span : 2 ≤ span D₁ := by
    refine Finset.one_lt_card.mpr ⟨content x, Finset.mem_image_of_mem _ hxD₁, content y,
      Finset.mem_image_of_mem _ hyD₁, ?_⟩
    intro h
    rcases content_adj hadj with h1 | h1 <;> omega
  have hper : χ'.ω.period = χ.ω.period := by
    have h1 : χ.ω.period = p := hχ.2
    have h2 : χ'.ω.period = p := hχ'.2
    omega
  obtain ⟨C₁, hC₁, he₁⟩ := Operators.corner_companion hχ.1.2.2.2 hχ'.1.2.2.2 hper hD hC
    hχ.1.2.1 hχ'.1.2.1 hsch.symm hD₁ hD₁span
  have hCc : CornerGluing.IsConnectedSkew χ'.D := hC
  have hC₁c : IsConnectedSkew C₁ :=
    CornerGluing.isConnectedSkew_component hCc.1.interior hC₁
  have hω : χ.ω.IsLegal := hχ.1.2.2.2
  have hη : χ'.ω.IsLegal := hχ'.1.2.2.2
  have hcF₁ : IsConnectedSkew (χ.ω.compose D₁) :=
    MarkedInner.IsLegal.isConnectedSkew_compose hω hD₁c
  have hcG₁ : IsConnectedSkew (χ'.ω.compose C₁) :=
    MarkedInner.IsLegal.isConnectedSkew_compose hη hC₁c
  have hsp := span_eq_of_cellSchur_eq hcF₁ hcG₁ he₁
  have s1 := MarkedInner.span_compose hD₁c hω
  have s2 := MarkedInner.span_compose hC₁c hη
  have hp1 : χ.ω.period = (p : ℤ) := hχ.2
  have hp2 : χ'.ω.period = (p : ℤ) := hχ'.2
  have hch : χ.IsChartOf χ.parent := ⟨0, translate_zero.symm⟩
  have hch' : χ'.IsChartOf χ'.parent := ⟨0, translate_zero.symm⟩
  have hw := (IsProperLegalOfPitch.span_data hχ hch).2.2.2.2
  have hw' := (IsProperLegalOfPitch.span_data hχ' hch').2.2.2.2
  have hpp := (IsProperLegalOfPitch.span_data hχ hch).2.2.2.1
  have hC₁span : 2 ≤ span C₁ := by
    by_contra hlt
    have h1 : (span C₁ : ℤ) ≤ 1 := by omega
    have h2 : (2 : ℤ) ≤ span D₁ := by exact_mod_cast hD₁span
    have h3 : (0 : ℤ) ≤ χ.ω.width := Int.natCast_nonneg _
    have h4 : (0 : ℤ) ≤ span C₁ := Int.natCast_nonneg _
    have h5 : (span (χ'.ω.compose C₁) : ℤ) = span (χ.ω.compose D₁) := by exact_mod_cast hsp.symm
    rw [s1, s2, hp1, hp2] at h5
    have h6 : (χ'.ω.width : ℤ) < p := by exact_mod_cast hw'
    have h7 : (2 : ℤ) ≤ p := by exact_mod_cast hpp
    nlinarith
  have hC₁card : 2 ≤ C₁.card := hC₁span.trans Finset.card_image_le
  have hsub : D₁ ⊆ χ.D := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hD₁sub : D₁ ⊆ southeastInterior χ.D := Finset.filter_subset _ _
  have hlt : D₁.card < χ.D.card := by
    have h1 := card_eq_span_add_card_southeastInterior hD.1
    have h2 := Finset.card_le_card hD₁sub
    have h3 := two_le_span_of_two_le_card hD hχ.1.2.1
    omega
  have harea := area_compose_lt hω hD hD₁c hsub hlt
  have hpl : (⟨D₁, χ.ω⟩ : Chart).IsProperLegal := ⟨hD₁c, hD₁card, hχ.1.2.2.1, hω⟩
  have hpl' : (⟨C₁, χ'.ω⟩ : Chart).IsProperLegal := ⟨hC₁c, hC₁card, hχ'.1.2.2.1, hη⟩
  exact ⟨⟨D₁, χ.ω⟩, ⟨C₁, χ'.ω⟩, ⟨⟨⟨hpl, hp1⟩, ⟨hpl', hp2⟩, he₁.symm⟩, harea,
    InnerEquiv.refl _, InnerEquiv.refl _⟩, rfl, rfl⟩

end SkewRestorationClock
