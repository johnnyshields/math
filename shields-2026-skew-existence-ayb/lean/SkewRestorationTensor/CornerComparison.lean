/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CornerComparison.lean (cited tensor)
import SkewRestorationTensor.CornerSkewBridge
import CornerGluing.CofactorAssembly
import CornerGluing.SchurAssociates
import CornerGluing.TransportFactors
import SkewRestorationTensor.DivisorComparison

/-!
# Matched smaller corners

The actual corner cofactor selects the substituted children in `sec:probes`. The mark and
attachment convention are unchanged on each side, and the source child has strictly smaller
area. This discharges corner transport in the inner recovery and divisor area induction.
-/

namespace SkewRestorationTensor

open SkewGluing SkewMarkedFactor

private def toCornerCase : SkewGluing.AttachCase → CornerGluing.AttachCase
  | .a => .a | .b => .b | .c => .c | .d => .d

private def toCornerMark (ω : SkewGluing.MarkedInner) : CornerGluing.MarkedInner :=
  ⟨ω.E, ω.W, ω.v, toCornerCase ω.case⟩

private theorem legal_toCornerMark (ω : SkewGluing.MarkedInner) :
    (toCornerMark ω).IsLegal ↔ ω.IsLegal := by
  rcases ω with ⟨E, W, v, k⟩
  have hm : ∀ k, (toCornerMark ⟨E, W, v, k⟩).IsMaximal ↔
      (SkewGluing.MarkedInner.mk E W v k).IsMaximal := by
    intro k
    cases k <;> exact Iff.rfl
  have hn : ∀ k, (toCornerMark ⟨E, W, v, k⟩).IsNarrow ↔
      (SkewGluing.MarkedInner.mk E W v k).IsNarrow := by
    intro k
    cases k <;> exact Iff.rfl
  have hr : ∀ k, (toCornerMark ⟨E, W, v, k⟩).RemovalsConnected ↔
      (SkewGluing.MarkedInner.mk E W v k).RemovalsConnected := by
    intro k
    cases k <;> exact Iff.rfl
  have hh : ∀ k, (toCornerMark ⟨E, W, v, k⟩).NoHatAdjacency ↔
      (SkewGluing.MarkedInner.mk E W v k).NoHatAdjacency := by
    intro k
    cases k <;> exact Iff.rfl
  have hnm : ∀ k, (toCornerMark ⟨E, W, v, k⟩).IsNonemptyMark ↔
      (SkewGluing.MarkedInner.mk E W v k).IsNonemptyMark := by
    intro k
    have hAM : (toCornerMark ⟨E, W, v, k⟩).AttachmentMatches ↔
        (SkewGluing.MarkedInner.mk E W v k).AttachmentMatches := by
      cases k <;>
        simp only [CornerGluing.MarkedInner.AttachmentMatches,
          SkewGluing.MarkedInner.AttachmentMatches, toCornerMark, toCornerCase, reduceCtorEq,
          true_implies, false_implies, and_true, true_and] <;> exact Iff.rfl
    unfold CornerGluing.MarkedInner.IsNonemptyMark SkewGluing.MarkedInner.IsNonemptyMark
    exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl hAM)))))
  have hvH : CornerGluing.vH E = SkewGluing.vH E := rfl
  have he : (toCornerMark ⟨E, W, v, k⟩).IsEmptyMark ↔
      (SkewGluing.MarkedInner.mk E W v k).IsEmptyMark := by
    cases k <;> simp [CornerGluing.MarkedInner.IsEmptyMark, SkewGluing.MarkedInner.IsEmptyMark,
      toCornerMark, toCornerCase, hvH]
  have hw : (toCornerMark ⟨E, W, v, k⟩).IsWellFormed ↔
      (SkewGluing.MarkedInner.mk E W v k).IsWellFormed :=
    and_congr Iff.rfl (or_congr he (hnm k))
  exact and_congr hw (and_congr (hm k) (and_congr (hn k) (and_congr (hr k) (hh k))))

private theorem toCornerMark_compose (ω : SkewGluing.MarkedInner) (D : Diagram) :
    (toCornerMark ω).compose D = ω.compose D := by
  rcases ω with ⟨E, W, v, k⟩
  cases k <;> rfl

private theorem cornerSchur_compose (ω : MarkedInner) (D : Diagram)
    (h : CornerGluing.IsSkew ((toCornerMark ω).compose D)) :
    CornerGluing.cellSchur ((toCornerMark ω).compose D) h = cellSchur (ω.compose D) := by
  rw [SkewRestorationTensor.cellSchur_eq_skew, toCornerMark_compose]

/-- A connected child of the source corner has an actual Schur-equal companion in the mate's
corner, since the low transport scalar cannot absorb its prime. -/
theorem equal_corner_companion {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    (hp : ω.period = η.period) {D C : Diagram}
    (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (ha : 2 ≤ D.card) (hb : 2 ≤ C.card)
    (hS : cellSchur (ω.compose D) = cellSchur (η.compose C))
    {X : Diagram} (hX : X ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D)) :
    ∃ Y ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      cellSchur (ω.compose X) = cellSchur (η.compose Y) := by
  have hω' := (legal_toCornerMark ω).mpr hω
  have hη' := (legal_toCornerMark η).mpr hη
  have hD' : CornerGluing.IsConnectedSkew D := hD
  have hC' : CornerGluing.IsConnectedSkew C := hC
  have hF := hω'.connected_compose hD'
  have hG := hη'.connected_compose hC'
  have hXc := CornerGluing.isConnectedSkew_component hD'.1.interior hX
  have hFX := hω'.connected_compose hXc
  have he : CornerGluing.cellSchur ((toCornerMark ω).compose D) hF.1 =
      CornerGluing.cellSchur ((toCornerMark η).compose C) hG.1 := by
    rwa [cornerSchur_compose, cornerSchur_compose]
  have hint := CornerGluing.interiorSchur_eq_of_cellSchur_eq hF hG he
  have hf : Irreducible (CornerGluing.cellSchur ((toCornerMark ω).compose X) hFX.1) :=
    hω'.irreducible_child hD' hX
  have hd := hω'.child_dvd_cofactor hD' ha hX
  rw [hint] at hd
  have hs := hω'.child_span_ge_period hD' hX
  change ω.period ≤ _ at hs
  rw [hp] at hs
  obtain ⟨⟨Y, hY⟩, hy⟩ := hη'.highSpan_factor_is_child hC' hb hf hs hd
  have hGY := hη'.connected_compose (CornerGluing.isConnectedSkew_component hC'.1.interior hY)
  refine ⟨Y, hY, ?_⟩
  have heq := CornerGluing.cellSchur_eq_of_associated hFX.1 hGY.1 hy
  rwa [cornerSchur_compose, cornerSchur_compose] at heq

private theorem area_compose_lt_of_connected_subset {ω : MarkedInner} (hω : ω.IsLegal)
    {D X : Diagram} (hD : IsConnectedSkew D) (hX : IsConnectedSkew X)
    (hsub : X ⊆ D) (hlt : X.card < D.card) : (ω.compose X).card < (ω.compose D).card := by
  rw [readout_compose_area hω.readoutLegal hD, readout_compose_area hω.readoutLegal hX]
  have h1 : numRows X ≤ numRows D := Finset.card_le_card (Finset.image_subset_image hsub)
  have h2 : numCols X ≤ numCols D :=
    Finset.card_le_card (Finset.image_subset_image (Finset.image_subset_image hsub))
  have h3 : span X ≤ span D := Finset.card_le_card (Finset.image_subset_image hsub)
  have h4 : 0 < ω.period.toNat := by have := hω.period_pos; omega
  have h5 := Nat.mul_lt_mul_of_pos_left hlt h4
  have h6 := Nat.mul_le_mul_left ω.W.card h1
  have h7 := Nat.mul_le_mul_left (Plan.hatMarkFin ω).card h2
  have h8 := Nat.mul_le_mul_left (Plan.hatMiddleFin ω).card h3
  omega

/-- Every nondiscrete source outer reduces to a matched pair of smaller charts with the same
respective marks. -/
theorem corner_comparison_step : CornerComparisonStep := by
  intro χ θ hχ hθ hp hS hI
  simp only [DiscreteInterior, not_forall, not_not] at hI
  obtain ⟨x, hx, y, hy, hadj⟩ := hI
  classical
  let I := CornerGluing.diagramInterior χ.D
  have hi : I = southeastInterior χ.D := rfl
  let X := I.filter fun z => CornerGluing.DiagReach I x z
  have hx' : x ∈ I := hi.symm ▸ hx
  have hy' : y ∈ I := hi.symm ▸ hy
  have hX : X ∈ CornerGluing.edgeComponents I :=
    CornerGluing.mem_edgeComponents.mpr ⟨x, hx', rfl⟩
  have hxX : x ∈ X := Finset.mem_filter.mpr ⟨hx', Relation.ReflTransGen.refl⟩
  have hyX : y ∈ X := Finset.mem_filter.mpr
    ⟨hy', Relation.ReflTransGen.single ⟨hx', hy', hadj⟩⟩
  have hxy : x ≠ y := by
    rintro rfl
    have he : |x.1 - x.1| + |x.2 - x.2| = 1 := hadj
    simp at he
  have hD : CornerGluing.IsConnectedSkew χ.D := hχ.1
  have hC : CornerGluing.IsConnectedSkew θ.D := hθ.1
  have hXc : IsConnectedSkew X := CornerGluing.isConnectedSkew_component hD.1.interior hX
  have hXa : 2 ≤ X.card := Finset.one_lt_card.mpr ⟨x, hxX, y, hyX, hxy⟩
  have hXs := two_le_span_of_two_le_card hXc hXa
  obtain ⟨Y, hY, he⟩ := equal_corner_companion hχ.2.2.2 hθ.2.2.2 hp hχ.1 hθ.1
    hχ.2.1 hθ.2.1 hS hX
  have hYc : IsConnectedSkew Y := CornerGluing.isConnectedSkew_component hC.1.interior hY
  have hspan := span_eq_of_cellSchur_eq (hχ.2.2.2.isConnectedSkew_compose hXc)
    (hθ.2.2.2.isConnectedSkew_compose hYc) he
  have hXs' : (2 : ℤ) ≤ span X := by exact_mod_cast hXs
  have he' : (span (χ.ω.compose X) : ℤ) = span (θ.ω.compose Y) := by exact_mod_cast hspan
  have hw := hθ.2.2.2.2.2.1.2
  have hwp : 0 < θ.ω.period := hθ.2.2.2.period_pos
  change χ.ω.period = θ.ω.period at hp
  rw [MarkedInner.span_compose hXc hχ.2.2.2, MarkedInner.span_compose hYc hθ.2.2.2, hp] at he'
  have hYs : 2 ≤ span Y := by
    by_contra! hl
    have hl' : (span Y : ℤ) ≤ 1 := by omega
    have := Int.natCast_nonneg χ.ω.width
    nlinarith
  have hYa : 2 ≤ Y.card := hYs.trans Finset.card_image_le
  have hXI : X ⊆ southeastInterior χ.D := hi ▸ Finset.filter_subset _ _
  have hsub : X ⊆ χ.D := hXI.trans (Finset.filter_subset _ _)
  have hlt : X.card < χ.D.card := by
    have hdim := card_eq_span_add_card_southeastInterior hχ.1.1
    have hsz := Finset.card_le_card hXI
    have hs := two_le_span_of_two_le_card hχ.1 hχ.2.1
    omega
  exact ⟨⟨X, χ.ω⟩, ⟨Y, θ.ω⟩, ⟨hXc, hXa, hχ.2.2.1, hχ.2.2.2⟩,
    ⟨hYc, hYa, hθ.2.2.1, hθ.2.2.2⟩, rfl, rfl, he,
    area_compose_lt_of_connected_subset hχ.2.2.2 hχ.1 hXc hsub hlt⟩

/-- For two supplied legal proper charts at the same pitch, the inner Schur functions agree. -/
theorem chart_inner_schur_eq {χ θ : Chart} (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal)
    (hp : χ.period = θ.period) (hS : cellSchur χ.parent = cellSchur θ.parent) :
    cellSchur χ.ω.E = cellSchur θ.ω.E :=
  chart_inner_schur_eq_of_mixed_corner (fun X Y hX hY hper hs _ hI =>
    corner_comparison_step X Y hX hY hper hs hI) hχ hθ hp hS

/-- After the matched corners and discrete selectors, the only premise of the one-step
divisor reduction is the comparison with a domino source outer. -/
theorem compare_chart_pair_of_domino (domino : DominoComparisonStep)
    {χ θ : Chart} {p : ℕ} (hχ : χ.IsProperLegal) (hθ : θ.IsProperLegal)
    (hp : χ.period = p) (hp' : θ.period = p)
    (hS : cellSchur χ.parent = cellSchur θ.parent)
    (hne : ¬ SameInnerUpToTurn χ.ω.E θ.ω.E) :
    ∃ g, g ∣ p ∧ 1 < g ∧ g < p ∧ HasProperPitch χ.parent g ∧
      HasProperPitch θ.parent g ∧ HasProperPitch χ.ω.E g ∧ HasProperPitch θ.ω.E g :=
  (compare_chart_pair_of_corner_and_domino corner_comparison_step domino hχ hθ hp hp' hS).2 hne

end SkewRestorationTensor
