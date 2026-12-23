-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointLowerFull.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointLowerFull.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointLowerFull.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointGcdOne
import SkewRibbonRecognition.BoundaryApp.EndpointPeriodic
import SkewRibbonRecognition.Charts.Bridge
import SkewRibbonRecognition.Cofaces.CofaceBlocks
import SkewRibbonRecognition.Endpoints.CellWords
import SkewRibbonRecognition.Endpoints.AreaBounds

/-!
# Lower FULL on the endpoint children

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`, the call of lower FULL on the actual equal
strict children).

The cell diagram of a connected normalized beta diagram has area `D.area` and cell Schur function
`D.schur` (`card_betaCells`, `cellSchur_betaCells`).  With neither `T = S` nor `T = S*`, lower
FULL (`lem:lower-full`, part (3)) applied to the strict child `S` of area below `n` gives a proper
source-minimal chart of `S` whose prescribed full fiber contains `T` (`endpoint_lower_full`).

`EndpointRestrictionExit` is reduced to `EndpointRestrictionChart`, which starts from that chart
(`endpointRestrictionExit_of_chart`), and that in turn to its two steps
(`endpointRestrictionChart_of_steps`): `EndpointRestrictionProducer`, the passage from the
lower-FULL chart to the restriction chart `ge:eq:endpoint-restriction` of `J` of period `g ∣ δ`, and
`EndpointNativeFold`, the native periodicity `ge:eq:endpoint-native` and the fold at `g ∤ r`.  At
`g ∣ r` the restriction chart is itself the conclusion, since `g ≤ δ ≤ v < r`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Comparison
  SkewRibbonRecognition.Endpoints

theorem card_betaCells {k : ℕ} (D : BetaDiagram (k + 1)) (hN : IsNorm D) (hc : D.Connected) :
    ((betaCells D).card : ℤ) = D.area := by
  rw [betaCells_eq_cells D hN hc, card_cells_int]
  have e := betaDiagramOf_profileOfConnected D hN hc
  unfold BetaDiagram.area
  rw [Finset.sum_sub_distrib]
  conv_rhs => rw [← e]
  rfl

theorem cellSchur_betaCells {k : ℕ} (D : BetaDiagram (k + 1)) (hN : IsNorm D)
    (hc : D.Connected) : cellSchur (betaCells D) = D.schur := by
  rw [betaCells_eq_cells D hN hc, cellSchur_cells, ← schurOf_betaDiagramOf,
    betaDiagramOf_profileOfConnected, schurOf_lambda]

/-- The actual strict child `S = D ◁ J` as a diagram. -/
noncomputable def childS (L : LandingData) : Diagram := betaCells (spliceS L)

/-- The actual strict child `T = J ◁ B` as a diagram. -/
noncomputable def childT (L : LandingData) : Diagram := betaCells (spliceT L)

theorem spliceS_norm (L : LandingData) : IsNorm (spliceS L) :=
  splice_norm _ _ (betaDiagramOf_isNorm _) (betaDiagramOf_isNorm _)

theorem spliceT_norm (L : LandingData) : IsNorm (spliceT L) :=
  splice_norm _ _ (betaDiagramOf_isNorm _) (betaDiagramOf_isNorm _)

/-- Under `ph:endpoint-splice`, the two strict children are connected, have equal cell Schur
functions, and `S` has area below `n`. -/
theorem children_facts (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) :
    IsConnectedSkew (childS L) ∧ IsConnectedSkew (childT L) ∧
      cellSchur (childS L) = cellSchur (childT L) ∧ (childS L).card < n := by
  obtain ⟨⟨-, -, -, -, hSc, hTc, hs, -, hSa, -, hEn⟩, -⟩ := hph hy
  refine ⟨betaCells_connected _ (spliceS_norm L) hSc, betaCells_connected _ (spliceT_norm L) hTc,
    ?_, ?_⟩
  · unfold childS childT
    rw [cellSchur_betaCells _ (spliceS_norm L) hSc, cellSchur_betaCells _ (spliceT_norm L) hTc,
      ← schurOf_lambda, ← schurOf_lambda, hs]
  · have := card_betaCells _ (spliceS_norm L) hSc
    unfold childS
    omega

/-- **`ge:endpoint-splice`, lower FULL on the equal strict children.**  With neither `T = S` nor
`T = S*`, the child `S` has a proper source-minimal chart whose prescribed full fiber contains
`T`. -/
theorem endpoint_lower_full (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n)
    (h1 : ¬ ∃ u, childT L = SkewGluing.translate u (childS L))
    (h2 : ¬ ∃ u, childT L = SkewGluing.translate u (SkewGluing.rotate (childS L))) :
    ∃ χ : Chart, χ.IsSourceMinimal (childS L) ∧
      childT L ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  obtain ⟨hS, hT, hs, hn⟩ := children_facts L n hy hph
  refine (lower_full_all hJ hS hn).2.2 (childT L) ⟨hT, hs.symm⟩ ?_
  rintro (h | h)
  · exact h1 h
  · exact h2 h

/-- **`ge:endpoint-splice`, from the lower-FULL chart through the `d ≥ 2` fold.**  Given a proper
source-minimal chart of the strict child `S` whose prescribed full fiber contains `T`, with neither
`T = S` nor `T = S*`: the exclusion of carried mixed roots, `g ≤ δ`, `g ∣ δ`, the restriction
`ge:eq:endpoint-restriction`, the native periodicity `ge:eq:endpoint-native` and the `d ≥ 2` fold give
the conclusion, or `d = 1`, where `K` is a row, the original mark is `Row_v` and both caps are the
literal `Row_δ`. -/
def EndpointRestrictionChart (L : LandingData) (n : ℕ) : Prop :=
  EndpointHyp L → EndpointSpliceStatement L n →
    (¬ ∃ u, childT L = SkewGluing.translate u (childS L)) →
    (¬ ∃ u, childT L = SkewGluing.translate u (SkewGluing.rotate (childS L))) →
    ∀ χ : Chart, χ.IsSourceMinimal (childS L) →
      childT L ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) →
      EndpointSpliceConclusion L ∨ LiteralCap L

/-- `EndpointRestrictionExit`, with lower FULL discharged. -/
theorem endpointRestrictionExit_of_chart (L : LandingData) (n : ℕ)
    (h : EndpointRestrictionChart L n) : EndpointRestrictionExit L n := by
  intro hy hph hJ h1 h2
  obtain ⟨χ, hχ, hT⟩ := endpoint_lower_full L n hy hph hJ h1 h2
  exact h hy hph h1 h2 χ hχ hT

/-- The original `00`-seam frame of the restriction chart in `ge:endpoint-splice`: at positive
width the chart is of type (a) with phases `(σ, τ) = (a, 0)` (the seam at `δ` forces `τ = 0`, the
seam at `N` forces `σ = a`); at width zero it is the canonical EMPTY chart. -/
def EndpointFrame (κ : Chart) : Prop :=
  (κ.ω.case = .a ∧ κ.ω.W.Nonempty ∧ κ.ω.IsPhases (κ.ω.width : ℤ) 0) ∨ κ.ω.W = ∅

/-- **`ge:endpoint-splice`, from the lower-FULL chart to `ge:eq:endpoint-restriction`.**  With neither
`T = S` nor `T = S*`, the exclusion of carried mixed roots, `g ≤ δ`, `g ∣ δ` and the restriction of
the lower-FULL chart of `S` to `J` give an actual proper ordinary or empty chart of `J` whose period
`g` divides `δ`, read in the original `00`-seam frame: type (a) with phases `(σ, τ) = (a, 0)`, or
EMPTY. -/
def EndpointRestrictionProducer (L : LandingData) (n : ℕ) : Prop :=
  EndpointHyp L → EndpointSpliceStatement L n →
    (¬ ∃ u, childT L = SkewGluing.translate u (childS L)) →
    (¬ ∃ u, childT L = SkewGluing.translate u (SkewGluing.rotate (childS L))) →
    ∀ χ : Chart, χ.IsSourceMinimal (childS L) →
      childT L ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) →
      ∃ κ : Chart, κ.IsProperLegal ∧ κ.IsChartOf L.μ.E ∧ ¬ κ.ω.case.IsMixed ∧
        EndpointFrame κ ∧ κ.period ∣ L.δ

/-- **`ge:endpoint-splice`, `ge:eq:endpoint-native` and the fold at `g ∤ r`.**  An actual proper
ordinary or empty chart of `J` of period `g ∣ δ`, `g ∤ r`, makes the zero-filled native words of `K`
`(r mod g)`-periodic; at `d = gcd (g, r) ≥ 2` the ordinary residue fold gives the conclusion, and at
`d = 1` the original mark is `Row_v` and both caps are the literal `Row_δ`. -/
def EndpointNativeFold (L : LandingData) (n : ℕ) : Prop :=
  EndpointHyp L → EndpointSpliceStatement L n →
    ∀ κ : Chart, κ.IsProperLegal → κ.IsChartOf L.μ.E → ¬ κ.ω.case.IsMixed →
      EndpointFrame κ → κ.period ∣ L.δ → ¬ κ.period ∣ L.μ.period →
      EndpointSpliceConclusion L ∨ LiteralCap L

/-- `EndpointRestrictionChart`, from its two steps; at `g ∣ r` the restriction chart is the
conclusion. -/
theorem endpointRestrictionChart_of_steps (L : LandingData) (n : ℕ)
    (hP : EndpointRestrictionProducer L n) (hF : EndpointNativeFold L n) :
    EndpointRestrictionChart L n := by
  intro hy hph h1 h2 χ hχ hT
  obtain ⟨κ, k1, k2, k3, k5, k4⟩ := hP hy hph h1 h2 χ hχ hT
  by_cases hr : κ.period ∣ L.μ.period
  · left; right
    refine ⟨κ, k1, k2, hr, ?_⟩
    have hW := hy.nonempty
    have hvr : (L.μ.width : ℤ) < L.μ.period :=
      MarkedInner.IsLegalNonempty.width_lt_period (ω := L.μ) ⟨L.legal, hW⟩
    have hκ : 0 < κ.period := k1.2.2.2.period_pos
    have hδ : 0 < L.δ := by have := hy.w_lt; unfold LandingData.δ; omega
    have hle := Int.le_of_dvd hδ k4
    have : L.δ ≤ L.μ.width := by unfold LandingData.δ; omega
    omega
  · exact hF hy hph κ k1 k2 k3 k5 k4 hr

/-- **`ge:endpoint-splice`**, with the branch `T = S`, the branch `T = S*`, lower FULL, the case
`g ∣ r` and the gcd-one exit discharged. -/
theorem endpoint_splice_steps (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n)
    (hP : EndpointRestrictionProducer L n) (hF : EndpointNativeFold L n) :
    EndpointSpliceConclusion L :=
  endpoint_splice_restriction L n hy hph hJ
    (endpointRestrictionExit_of_chart L n (endpointRestrictionChart_of_steps L n hP hF))

end SkewRibbonRecognition
