-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ProbeGaugeTransport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ProbeGaugeTransport.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ProbeGaugeTransport.lean (dependency closure of the cell admission)
import SkewPeriodComparison.CandidateHighQuotient
import SkewGluing.NecessityReduction.Statements
import CornerGluing.ComponentTranslation
import CornerGluing.InteriorProfile
import SkewGluing.OlsonHarris.Plan.MurnaghanNakayama.Derivation

/-!
# Gauge transport for ordinary probes

The positive ordinary gauge keeps the literal parent and the inner. Antitransposition reverses
the diagonal step, so the southeast interior and its components also need a unit translation.
The translated component, not the untranslated antitranspose, is the actual inherited component.
-/

noncomputable section

namespace SkewPeriodComparison
namespace ProbeGaugeTransport

open Finset SkewGluing SkewMarkedFactor
open CornerGluing (diagramInterior HasDiscreteInterior)

/-- The actual antitransposed southeast-interior cell map. -/
def antiInterior (D : Diagram) : Diagram := SkewGluing.translate (-eCell) (antitranspose D)

/-- Antitransposition exchanges the two cells of each southeast diagonal pair. The southeast
interior is therefore the antitransposed old interior translated by `-e`. -/
theorem diagramInterior_antitranspose (D : Diagram) :
    diagramInterior (antitranspose D) = antiInterior (diagramInterior D) := by
  ext x
  change (x ∈ (antitranspose D).filter (fun y => y + eCell ∈ antitranspose D)) ↔
    x ∈ SkewGluing.translate (-eCell) (antitranspose (diagramInterior D))
  rw [mem_filter, mem_translate, sub_neg_eq_add, mem_antitranspose',
    mem_antitranspose', mem_antitranspose', CornerGluing.diagramInterior, mem_filter]
  change (atVec x ∈ D ∧ atVec (x + eCell) ∈ D) ↔
    atVec (x + eCell) ∈ D ∧ atVec (x + eCell) + eCell ∈ D
  rw [atVec_add, atVec_eCell, add_assoc, neg_add_cancel, add_zero]
  exact and_comm

private def antiCells : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  Function.Involutive.toPerm atVec atVec_atVec

private lemma corner_components_antitranspose (D : Diagram) :
    CornerGluing.edgeComponents (antitranspose D) =
      (CornerGluing.edgeComponents D).image antitranspose := by
  change CornerGluing.edgeComponents (D.image antiCells) =
    (CornerGluing.edgeComponents D).image (Finset.image antiCells)
  apply CornerGluing.edgeComponents_image
  intro a b
  change SkewGluing.CellAdj (atVec a) (atVec b) ↔ SkewGluing.CellAdj a b
  exact cellAdj_atVec_iff

/-- The actual interior components are transported as a finite set, before any Schur values
are collected. -/
theorem interior_components_antitranspose (D : Diagram) :
    CornerGluing.edgeComponents (diagramInterior (antitranspose D)) =
      (CornerGluing.edgeComponents (diagramInterior D)).image antiInterior := by
  rw [diagramInterior_antitranspose]
  change CornerGluing.edgeComponents
    (CornerGluing.translate (-eCell) (antitranspose (diagramInterior D))) = _
  rw [CornerGluing.edgeComponents_translate, corner_components_antitranspose, image_image]
  rfl

private lemma antiInterior_injective : Function.Injective antiInterior := by
  intro A B h
  apply antitranspose_injective
  exact SkewGluing.translate_injective _ h

private lemma antiInterior_card (D : Diagram) : (antiInterior D).card = D.card := by
  rw [antiInterior, SkewGluing.Plan.MN.card_translate, card_antitranspose]

private lemma antiInterior_span (D : Diagram) : span (antiInterior D) = span D := by
  rw [antiInterior, span_translate, span_antitranspose]

private lemma antiInterior_schur (D : Diagram) :
    cellSchur (antiInterior D) = schurInvolution (cellSchur D) := by
  rw [antiInterior, cellSchur_translate, cellSchur_antitranspose]

private lemma ribbon_antitranspose {V : Diagram} (hV : Plan.IsRibbon V) :
    Plan.IsRibbon (antitranspose V) := by
  refine ⟨isConnectedSkew_antitranspose hV.1, ?_⟩
  rw [card_antitranspose, span_antitranspose]
  exact hV.2

private lemma ribbon_antiInterior {V : Diagram} (hV : Plan.IsRibbon V) :
    Plan.IsRibbon (antiInterior V) := by
  refine ⟨isConnectedSkew_translate _ (isConnectedSkew_antitranspose hV.1), ?_⟩
  rw [antiInterior_card, antiInterior_span]
  exact hV.2

/-- The transported outer: either the same outer or its actual antitranspose. -/
def gaugeOuter (flipped : Bool) (D : Diagram) : Diagram :=
  if flipped then antitranspose D else D

/-- For a component of the southeast interior the flipped branch has the additional translation. -/
def gaugeComponent (flipped : Bool) (V : Diagram) : Diagram :=
  if flipped then antiInterior V else V

/-- One positive reading provided by `lem:oo-positive-gauge`, with its literal placement rule. -/
structure PositiveReading (supplied : MarkedInner) where
  mark : MarkedInner
  legal : mark.IsLegal
  ordinary : mark.IsOrdinary
  inner_eq : mark.E = supplied.E
  width_eq : mark.width = supplied.width
  period_eq : mark.period = supplied.period
  phase_pos : 0 < ordinaryProbePhase mark
  phase_lt : ordinaryProbePhase mark < 2 * mark.period
  flipped : Bool
  placement : ∀ D : Diagram, D.Nonempty → supplied.compose D = mark.compose (gaugeOuter flipped D)

/-- Package the positive mark separately from the geometry transported through it. -/
theorem exists_positiveReading {η : MarkedInner} (hl : η.IsReadoutLegal) (ho : η.IsOrdinary) :
    Nonempty (PositiveReading η) := by
  obtain ⟨η', hl', ho', hE, hw, hP, ⟨g, hkind, hplace⟩, -, hphase, hbound, -⟩ :=
    oo_positive_pullback hl ho
  rcases hkind with rfl | rfl
  · exact ⟨⟨η', hl', ho', hE, hw, hP, hphase, hbound, false, hplace⟩⟩
  · exact ⟨⟨η', hl', ho', hE, hw, hP, hphase, hbound, true, hplace⟩⟩

/-- The chosen change of outer is its own inverse. -/
theorem gaugeOuter_involutive (b : Bool) : Function.Involutive (gaugeOuter b) := by
  intro D
  cases b <;> simp [gaugeOuter, antitranspose_antitranspose]

/-- Both gauges preserve the number of cells of every outer, including output ribbons. -/
theorem gaugeOuter_card (b : Bool) (D : Diagram) : (gaugeOuter b D).card = D.card := by
  cases b <;> simp [gaugeOuter, card_antitranspose]

/-- The span of the actual outer survives the re-reading. -/
theorem gaugeOuter_span (b : Bool) (D : Diagram) : span (gaugeOuter b D) = span D := by
  cases b <;> simp [gaugeOuter, span_antitranspose]

/-- Edge connectivity and skewness in the chosen reading. -/
theorem gaugeOuter_connected (b : Bool) {D : Diagram} (hD : IsConnectedSkew D) :
    IsConnectedSkew (gaugeOuter b D) := by
  cases b
  · exact hD
  · exact isConnectedSkew_antitranspose hD

/-- The chosen change carries ribbons to ribbons in either direction. -/
theorem gaugeOuter_ribbon (b : Bool) {D : Diagram} (hD : Plan.IsRibbon D) :
    Plan.IsRibbon (gaugeOuter b D) := by
  cases b
  · exact hD
  · exact ribbon_antitranspose hD

/-- The actual interior of the re-read outer. -/
theorem gauge_interior (b : Bool) (D : Diagram) :
    diagramInterior (gaugeOuter b D) = gaugeComponent b (diagramInterior D) := by
  cases b
  · rfl
  · exact diagramInterior_antitranspose D

/-- The actual ordered geometry may change, but the component partition is its exact image. -/
theorem gauge_components (b : Bool) (D : Diagram) :
    CornerGluing.edgeComponents (diagramInterior (gaugeOuter b D)) =
      (CornerGluing.edgeComponents (diagramInterior D)).image (gaugeComponent b) := by
  cases b
  · change _ = Finset.image id _
    rw [image_id]
    rfl
  · exact interior_components_antitranspose D

/-- The number of actual interior components is preserved. -/
theorem gauge_component_count (b : Bool) (D : Diagram) :
    (CornerGluing.edgeComponents (diagramInterior (gaugeOuter b D))).card =
      (CornerGluing.edgeComponents (diagramInterior D)).card := by
  rw [gauge_components, card_image_of_injective]
  cases b
  · exact Function.injective_id
  · exact antiInterior_injective

/-- The interior area is preserved, in particular the number of isolated source cells. -/
theorem gauge_interior_card (b : Bool) (D : Diagram) :
    (diagramInterior (gaugeOuter b D)).card = (diagramInterior D).card := by
  rw [gauge_interior]
  cases b
  · rfl
  · exact antiInterior_card _

/-- Discreteness survives the actual component transport. -/
theorem gauge_discrete (b : Bool) {D : Diagram} (h : HasDiscreteInterior D) :
    HasDiscreteInterior (gaugeOuter b D) := by
  intro C hC
  rw [gauge_components] at hC
  obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hC
  cases b
  · exact h Z hZ
  · exact (antiInterior_card Z).trans (h Z hZ)

/-- The new component has the old span. -/
theorem gauge_component_span (b : Bool) (V : Diagram) : span (gaugeComponent b V) = span V := by
  cases b
  · rfl
  · exact antiInterior_span V

/-- The Schur polynomial on the flipped component is the usual involution of the old one. -/
theorem gauge_component_schur (b : Bool) (V : Diagram) :
    cellSchur (gaugeComponent b V) = if b then schurInvolution (cellSchur V) else cellSchur V := by
  cases b
  · rfl
  · exact antiInterior_schur V

/-- The actual uniform family remains uniform, with its inherited component transported as a cell
set as well as a polynomial. -/
theorem gauge_uniform_ribbons (b : Bool) {D V : Diagram}
    (h : ∀ Z ∈ CornerGluing.edgeComponents (diagramInterior D),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V) :
    ∀ C ∈ CornerGluing.edgeComponents (diagramInterior (gaugeOuter b D)),
      Plan.IsRibbon C ∧ cellSchur C = cellSchur (gaugeComponent b V) := by
  intro C hC
  rw [gauge_components] at hC
  obtain ⟨Z, hZ, rfl⟩ := mem_image.mp hC
  obtain ⟨hr, hf⟩ := h Z hZ
  cases b
  · exact ⟨hr, hf⟩
  · exact ⟨ribbon_antiInterior hr, by rw [gauge_component_schur, gauge_component_schur, hf]⟩

/-- Transport the actual corner power, retaining the complete new component function. -/
theorem gauge_corner_power (b : Bool) {D V : Diagram} {t : ℕ}
    (h : cellSchur (diagramInterior D) = cellSchur V ^ t) :
    cellSchur (diagramInterior (gaugeOuter b D)) = cellSchur (gaugeComponent b V) ^ t := by
  rw [gauge_interior, gauge_component_schur, gauge_component_schur, h]
  cases b <;> simp

/-- An actual inherited component is still an actual component in the new outer. -/
theorem gauge_component_mem (b : Bool) {D V : Diagram}
    (h : V ∈ CornerGluing.edgeComponents (diagramInterior D)) :
    gaugeComponent b V ∈ CornerGluing.edgeComponents (diagramInterior (gaugeOuter b D)) := by
  rw [gauge_components]
  exact mem_image_of_mem _ h

/-- Components are ribbons after either choice of reading. -/
theorem gauge_component_ribbon (b : Bool) {V : Diagram} (hV : Plan.IsRibbon V) :
    Plan.IsRibbon (gaugeComponent b V) := by
  cases b
  · exact hV
  · exact ribbon_antiInterior hV

namespace PositiveReading

variable {ω η : MarkedInner}

/-- The re-read chart has the same parent, not just the same Schur function. -/
theorem parent_eq (G : PositiveReading η) {D : Diagram} (hD : D.Nonempty) :
    (Chart.mk (gaugeOuter G.flipped D) G.mark).parent = (Chart.mk D η).parent :=
  (G.placement _ hD).symm

/-- The inherited component composition is unchanged up to the actual outer translation. -/
theorem component_compose_translate (G : PositiveReading η) {V : Diagram} (hV : V.Nonempty) :
    ∃ u : ℤ × ℤ,
      G.mark.compose (gaugeComponent G.flipped V) = SkewGluing.translate u (η.compose V) := by
  have hp := G.placement V hV
  cases hb : G.flipped
  · refine ⟨0, ?_⟩
    rw [SkewGluing.translate_zero]
    simpa only [hb, gaugeOuter, gaugeComponent, Bool.false_eq_true, ite_false] using hp.symm
  · refine ⟨G.mark.outerShift (-eCell), ?_⟩
    have hv : (antitranspose V).Nonempty := antitranspose_nonempty_iff.mpr hV
    change η.compose V = G.mark.compose (gaugeOuter G.flipped V) at hp
    rw [hb] at hp
    change η.compose V = G.mark.compose (antitranspose V) at hp
    change G.mark.compose (SkewGluing.translate (-eCell) (antitranspose V)) = _
    rw [MarkedInner.compose_translate_outer _ hv, ← hp]

/-- The inherited inner equality survives even though the actual component is translated. -/
theorem inherited_schur (Gω : PositiveReading ω) (Gη : PositiveReading η)
    {V : Diagram} (hV : V.Nonempty) (h : cellSchur (η.compose V) = cellSchur ω.E) :
    cellSchur (Gη.mark.compose (gaugeComponent Gη.flipped V)) = cellSchur Gω.mark.E := by
  obtain ⟨u, hu⟩ := Gη.component_compose_translate hV
  rw [hu, cellSchur_translate, Gω.inner_eq, h]

/-- The new proper chart follows from the old readout-legal chart, including the vertical
empty datum as a supplied reading. -/
theorem proper (G : PositiveReading η) {D : Diagram}
    (h : (Chart.mk D η).IsProperReadoutLegal) :
    (Chart.mk (gaugeOuter G.flipped D) G.mark).IsProperLegal := by
  refine ⟨gaugeOuter_connected G.flipped h.1, ?_, ?_, G.legal⟩
  · change 2 ≤ (gaugeOuter G.flipped D).card
    rw [gaugeOuter_card]
    exact h.2.1
  · change 2 ≤ G.mark.E.card
    rw [G.inner_eq]
    exact h.2.2.1

/-- The width and inner span, hence the score used for source minimality, are unchanged. -/
theorem score_eq (G : PositiveReading η) (D : Diagram) :
    (Chart.mk (gaugeOuter G.flipped D) G.mark).score = (Chart.mk D η).score := by
  change toLex (G.mark.width, span G.mark.E) = toLex (η.width, span η.E)
  rw [G.width_eq, G.inner_eq]

/-- An actual chart presentation carries the same parent translate through the new gauge. -/
theorem chartOf (G : PositiveReading η) {D F : Diagram} (hD : D.Nonempty)
    (h : (Chart.mk D η).IsChartOf F) :
    (Chart.mk (gaugeOuter G.flipped D) G.mark).IsChartOf F := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, by rw [G.parent_eq hD]; exact hu⟩

/-- Source-minimality at the actual parent is preserved. No comparison of old and new
mark functions enters the minimum calculation. -/
theorem sourceMinimal (G : PositiveReading η) {D F : Diagram}
    (h : (Chart.mk D η).IsSourceMinimal F) :
    (Chart.mk (gaugeOuter G.flipped D) G.mark).IsSourceMinimal F := by
  have hProper : (Chart.mk D η).IsProperReadoutLegal :=
    ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.readoutLegal⟩
  refine ⟨G.proper hProper, G.chartOf h.1.1.2.1 h.2.1, ?_⟩
  intro χ hχ hF
  rw [G.score_eq]
  exact h.2.2 χ hχ hF

/-- Return a positive-reading outer to the supplied gauge without changing the composite. -/
theorem return_placement (G : PositiveReading η) {J : Diagram} (hJ : J.Nonempty) :
    η.compose (gaugeOuter G.flipped J) = G.mark.compose J := by
  have h' : (gaugeOuter G.flipped J).Nonempty := Finset.card_pos.mp
    (by rw [gaugeOuter_card]; exact Finset.card_pos.mpr hJ)
  rw [G.placement _ h', gaugeOuter_involutive G.flipped]

/-- Back-transport of an output ribbon. Readout legality is used for the supplied mark,
so the admitted vertical empty gauge is not silently excluded. -/
theorem return_proper (G : PositiveReading η) (hη : η.IsReadoutLegal)
    {J : Diagram} (hJ : Plan.IsRibbon J) (hJp : (Chart.mk J G.mark).IsProperLegal) :
    Plan.IsRibbon (gaugeOuter G.flipped J) ∧
      (Chart.mk (gaugeOuter G.flipped J) η).IsProperReadoutLegal := by
  refine ⟨gaugeOuter_ribbon G.flipped hJ, gaugeOuter_connected G.flipped hJ.1, ?_, ?_, hη⟩
  · change 2 ≤ (gaugeOuter G.flipped J).card
    rw [gaugeOuter_card]
    exact hJp.2.1
  · change 2 ≤ η.E.card
    rw [← G.inner_eq]
    exact hJp.2.2.1

end PositiveReading

private lemma corner_power_of_uniform {D V : Diagram} (hD : IsSkew D)
    {t : ℕ} (ht : (CornerGluing.edgeComponents (diagramInterior D)).card = t)
    (h : ∀ Z ∈ CornerGluing.edgeComponents (diagramInterior D), cellSchur Z = cellSchur V) :
    cellSchur (diagramInterior D) = cellSchur V ^ t := by
  have hs := CornerGluing.IsSkew.interior hD
  rw [SkewRibbonPeriod.skewCellSchur_eq_corner hs, CornerGluing.cellSchur]
  calc
    _ = ∏ _Z ∈ (CornerGluing.edgeComponents (diagramInterior D)).attach, cellSchur V := by
      refine prod_congr rfl fun Z _ => ?_
      have hz := CornerGluing.isConnectedSkew_component hs Z.2
      rw [← CornerGluing.cellSchur_eq_connected hz, ← SkewRibbonPeriod.skewCellSchur_eq_corner hz.1]
      exact h Z.val Z.property
    _ = _ := by rw [prod_const, card_attach, ht]

/-- Input data for the positive ordinary probe theorem, transported from the two supplied
charts. The corner power is recomputed from the new inherited component. -/
theorem transport_probe_inputs {ω η : MarkedInner} (Gω : PositiveReading ω)
    (Gη : PositiveReading η) {D Y V : Diagram}
    (hD : (Chart.mk D ω).IsProperReadoutLegal) (hY : (Chart.mk Y η).IsProperReadoutLegal)
    (hV : Plan.IsRibbon V)
    (hVmem : V ∈ CornerGluing.edgeComponents (diagramInterior Y))
    (hparent : cellSchur (ω.compose D) = cellSchur (η.compose Y))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hdis : HasDiscreteInterior D) {t : ℕ}
    (hcountD : (diagramInterior D).card = t)
    (hcountY : (CornerGluing.edgeComponents (diagramInterior Y)).card = t)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (diagramInterior Y),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V) :
    let D' := gaugeOuter Gω.flipped D
    let Y' := gaugeOuter Gη.flipped Y
    let V' := gaugeComponent Gη.flipped V
    (Chart.mk D' Gω.mark).IsProperLegal ∧ (Chart.mk Y' Gη.mark).IsProperLegal ∧
    cellSchur (Gω.mark.compose D') = cellSchur (Gη.mark.compose Y') ∧
    cellSchur (Gη.mark.compose V') = cellSchur Gω.mark.E ∧
    HasDiscreteInterior D' ∧ (diagramInterior D').card = t ∧
    (CornerGluing.edgeComponents (diagramInterior Y')).card = t ∧
    Plan.IsRibbon V' ∧ V' ∈ CornerGluing.edgeComponents (diagramInterior Y') ∧
    span V' = span V ∧
    (∀ Z ∈ CornerGluing.edgeComponents (diagramInterior Y'),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V') ∧
    cellSchur (diagramInterior Y') = cellSchur V' ^ t := by
  intro D' Y' V'
  refine ⟨Gω.proper hD, Gη.proper hY, ?_, Gω.inherited_schur Gη hV.1.2.1 hinner,
    gauge_discrete Gω.flipped hdis, (gauge_interior_card _ _).trans hcountD,
    (gauge_component_count _ _).trans hcountY, gauge_component_ribbon Gη.flipped hV,
    gauge_component_mem Gη.flipped hVmem, gauge_component_span Gη.flipped V,
    gauge_uniform_ribbons Gη.flipped hcomp,
    gauge_corner_power Gη.flipped (corner_power_of_uniform hY.1.1 hcountY
      (fun Z hZ => (hcomp Z hZ).2))⟩
  change cellSchur (Gω.mark.compose (gaugeOuter Gω.flipped D)) =
    cellSchur (Gη.mark.compose (gaugeOuter Gη.flipped Y))
  rwa [← Gω.placement _ hD.1.2.1, ← Gη.placement _ hY.1.2.1]

/-- Transport the two constructed probes back to their supplied gauges. The literal placement
identities preserve connectedness, Schur equality, each area bound, and the two outer sizes. -/
theorem return_probe_pair {ω η : MarkedInner} (Gω : PositiveReading ω)
    (Gη : PositiveReading η) (hω : ω.IsReadoutLegal) (hη : η.IsReadoutLegal)
    {J B : Diagram} (hJ : Plan.IsRibbon J) (hB : Plan.IsRibbon B)
    (hJp : (Chart.mk J Gω.mark).IsProperLegal) (hBp : (Chart.mk B Gη.mark).IsProperLegal)
    (hEq : cellSchur (Gω.mark.compose J) = cellSchur (Gη.mark.compose B))
    (hArea : (Gω.mark.compose J).card = (Gη.mark.compose B).card)
    {M n : ℕ} (hBound : (Gω.mark.compose J).card ≤ M) (hstrict : M < n) :
    let J' := gaugeOuter Gω.flipped J
    let B' := gaugeOuter Gη.flipped B
    Plan.IsRibbon J' ∧ Plan.IsRibbon B' ∧ J'.card = J.card ∧ B'.card = B.card ∧
    (Chart.mk J' ω).IsProperReadoutLegal ∧ (Chart.mk B' η).IsProperReadoutLegal ∧
    IsConnectedSkew (ω.compose J') ∧ IsConnectedSkew (η.compose B') ∧
    ω.compose J' = Gω.mark.compose J ∧ η.compose B' = Gη.mark.compose B ∧
    cellSchur (ω.compose J') = cellSchur (η.compose B') ∧
    (ω.compose J').card = (η.compose B').card ∧ (ω.compose J').card ≤ M ∧ M < n := by
  intro J' B'
  obtain ⟨hJ', hp⟩ := Gω.return_proper hω hJ hJp
  obtain ⟨hB', hq⟩ := Gη.return_proper hη hB hBp
  have hJplace : ω.compose J' = Gω.mark.compose J := Gω.return_placement hJ.1.2.1
  have hBplace : η.compose B' = Gη.mark.compose B := Gη.return_placement hB.1.2.1
  exact ⟨hJ', hB', gaugeOuter_card _ _, gaugeOuter_card _ _, hp, hq,
    hJplace.symm ▸ Gω.legal.isConnectedSkew_compose hJ.1,
    hBplace.symm ▸ Gη.legal.isConnectedSkew_compose hB.1, hJplace, hBplace,
    by rwa [hJplace, hBplace], by rwa [hJplace, hBplace], hJplace.symm ▸ hBound, hstrict⟩

end ProbeGaugeTransport
end SkewPeriodComparison
