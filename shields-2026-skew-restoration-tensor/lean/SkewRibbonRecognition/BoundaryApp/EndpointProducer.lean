-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointProducer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointProducer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointProducer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointRestriction
import SkewGluing.Lines.Mates

/-!
# From lower FULL to the restriction chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`, the paragraphs from "Otherwise lower FULL is
applied" to `ge:eq:endpoint-restriction`).

`EndpointLowerChart L n χ` is the setting of the lower-FULL call: neither `T = S` nor `T = S*`, and
`χ` is a proper source-minimal chart of the strict child `S` whose prescribed full fiber contains
`T`.  The steps of the paper are named:

* `EndpointMixedExclusion`: the exclusion of carried mixed roots at the actual seams;
* `EndpointPeriodLe`: `g ≤ δ`, by the clean comparison of the proper returns;
* `EndpointPeriodDvd`: the identical end windows reconstruct the same unmarked `K` with a carried
  mark, and the seam counts `ge:eq:seam-count-zero`, `ge:eq:seam-count-one` give `g ∣ δ`;
* `EndpointFrameOf`: in the original `00`-seam frame, type (b) is excluded at positive width and a
  type-(a) chart has phases `(a, 0)`.

A line outer reduces to the literal or rotational cases (`endpoint_nonline`, proved): its mate
outer is the same line, so `T` is a translate of `S` or of `S*`.  With `endpoint_restriction`,
`endpointRestrictionProducer_of_steps` assembles `EndpointRestrictionProducer`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The setting of the lower-FULL call in `ge:endpoint-splice`. -/
def EndpointLowerChart (L : LandingData) (n : ℕ) (χ : Chart) : Prop :=
  EndpointHyp L ∧ EndpointSpliceStatement L n ∧
    (¬ ∃ u, childT L = SkewGluing.translate u (childS L)) ∧
    (¬ ∃ u, childT L = SkewGluing.translate u (SkewGluing.rotate (childS L))) ∧
    χ.IsSourceMinimal (childS L) ∧ childT L ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)

/-- A line outer: a row or a column. -/
def LineOuter (D : Diagram) : Prop := IsRowDiagram D ∨ IsColumnDiagram D

/-- **`ge:endpoint-splice`, the exclusion of carried mixed roots.**  At a nonline outer, a carried
type-(d) row word and the actual seam give `X_S(N - g) = X_S(N) = 0`, contrary to the terminal
private row of `T`; a carried type-(c) first private column gives `Y_S(g) = 1`, contrary to
`Y_T(g + δ) = 0`.  So the lower-FULL chart is not mixed. -/
def EndpointMixedExclusion (L : LandingData) (n : ℕ) : Prop :=
  ∀ χ : Chart, EndpointLowerChart L n χ → ¬ LineOuter χ.D → ¬ χ.ω.case.IsMixed

/-- **`ge:endpoint-splice`, `g ≤ δ`.**  At a nonline ordinary or EMPTY lower-FULL chart, a period
above `δ` puts every proper return strictly between `δ` and `N`, where the clean comparison makes
every unmatched return string constant, the outer a line, and crossed roots carried with
`g ∣ δ`. -/
def EndpointPeriodLe (L : LandingData) (n : ℕ) : Prop :=
  ∀ χ : Chart, EndpointLowerChart L n χ → ¬ LineOuter χ.D → ¬ χ.ω.case.IsMixed →
    χ.period ≤ L.δ

/-- **`ge:endpoint-splice`, `g ∣ δ`.**  With `g ≤ δ` the identical end windows reconstruct the same
unmarked `K`, equal-period mark uniqueness and the equal-period comparison lemma make its mark
carried, and the seam counts `ge:eq:seam-count-zero` (type (a), horizontal EMPTY) and
`ge:eq:seam-count-one` (type (b)) return a line outer whenever `g ∤ δ`. -/
def EndpointPeriodDvd (L : LandingData) (n : ℕ) : Prop :=
  ∀ χ : Chart, EndpointLowerChart L n χ → ¬ LineOuter χ.D → ¬ χ.ω.case.IsMixed →
    χ.period ≤ L.δ → χ.period ∣ L.δ

/-- **`ge:endpoint-splice`, the original `00`-seam frame.**  At positive width type (b) would have
native row value one at the seam phase `a`, contrary to `X_S(N) = 0`; in type (a) the seam at `δ`
forces `τ = 0` and the seam at `N` forces `σ = a`. -/
def EndpointFrameOf (L : LandingData) (n : ℕ) : Prop :=
  ∀ χ : Chart, EndpointLowerChart L n χ → ¬ LineOuter χ.D → ¬ χ.ω.case.IsMixed →
    χ.period ∣ L.δ → EndpointFrame χ

/-- A row is a translate of its rotation. -/
theorem rotate_eq_translate_of_row {D : Diagram} (hD : IsConnectedSkew D) (hr : IsRowDiagram D) :
    ∃ w, SkewGluing.rotate D = SkewGluing.translate w D := by
  have hr' : IsRowDiagram (SkewGluing.rotate D) := by
    obtain ⟨r, hr⟩ := hr
    refine ⟨-r, fun x hx => ?_⟩
    have := hr (-x) (mem_rotate.1 hx)
    simp only [Prod.fst_neg] at this; omega
  exact eq_translate_of_row hD (isConnectedSkew_rotate hD) hr hr' (Chart.card_rotate D)

/-- A line is a translate of its rotation. -/
theorem rotate_eq_translate_of_line {D : Diagram} (hD : IsConnectedSkew D) (hl : LineOuter D) :
    ∃ w, SkewGluing.rotate D = SkewGluing.translate w D := by
  rcases hl with hr | hc
  · exact rotate_eq_translate_of_row hD hr
  · obtain ⟨w, hw⟩ := rotate_eq_translate_of_row (isConnectedSkew_antitranspose hD)
      (isRowDiagram_antitranspose hc)
    refine ⟨atVec w, ?_⟩
    have e := congrArg antitranspose hw
    rw [← rotate_antitranspose, antitranspose_antitranspose, antitranspose_translate,
      antitranspose_antitranspose] at e
    exact e

/-- A connected diagram with the function of a line is a translate of that line. -/
theorem eq_translate_of_line {D A : Diagram} (hD : IsConnectedSkew D) (hA : IsConnectedSkew A)
    (hs : cellSchur A = cellSchur D) (hl : LineOuter D) : ∃ v, A = SkewGluing.translate v D := by
  have rowCase : ∀ {D A : Diagram}, IsConnectedSkew D → IsConnectedSkew A →
      cellSchur A = cellSchur D → IsRowDiagram D → ∃ v, A = SkewGluing.translate v D := by
    intro D A hD hA hs hr
    have hn := numRows_eq_of_cellSchur_eq hA hD hs
    rw [numRows_eq_one_of_isRow hD.2.1 hr] at hn
    exact eq_translate_of_row hD hA hr (isRowDiagram_of_numRows_eq_one hn)
      (card_eq_of_cellSchur_eq hD hA.1 hs)
  rcases hl with hr | hc
  · exact rowCase hD hA hs hr
  · obtain ⟨v, hv⟩ := rowCase (isConnectedSkew_antitranspose hD) (isConnectedSkew_antitranspose hA)
      (by rw [cellSchur_antitranspose, cellSchur_antitranspose, hs])
      (isRowDiagram_antitranspose hc)
    refine ⟨atVec v, ?_⟩
    have e := congrArg antitranspose hv
    rw [antitranspose_antitranspose, antitranspose_translate, antitranspose_antitranspose] at e
    exact e

/-- **`ge:endpoint-splice`, a line outer.**  A line outer reduces to the literal or rotational
cases already treated: its mate outer is the same line, so `T` is a translate of `S` or of `S*`. -/
theorem endpoint_nonline {L : LandingData} {n : ℕ} {χ : Chart} (h : EndpointLowerChart L n χ) :
    ¬ LineOuter χ.D := by
  intro hl
  obtain ⟨-, -, h1, h2, hχ, hT⟩ := h
  have hD : IsConnectedSkew χ.D := hχ.1.1
  obtain ⟨t0, ht0⟩ := hχ.2.1
  obtain ⟨F', ⟨A, hA, -, hQ, hF⟩, t1, ht1⟩ := hT
  obtain ⟨v, hv⟩ := eq_translate_of_line hD hA hQ hl
  have hS : childS L = SkewGluing.translate t0 (χ.ω.compose χ.D) := ht0
  rcases hF with rfl | rfl
  · apply h1
    refine ⟨t1 + χ.ω.outerShift v + -t0, ?_⟩
    rw [ht1, hv, MarkedInner.compose_translate_outer v hD.2.1, hS, SkewGluing.translate_translate,
      SkewGluing.translate_translate]
    congr 1; abel
  · apply h2
    obtain ⟨w, hw⟩ := rotate_eq_translate_of_line hD hl
    -- `A` is a translate of the rotation of `D`
    have hA' : A = SkewGluing.translate (v + -w) (SkewGluing.rotate χ.D) := by
      rw [hv, hw, SkewGluing.translate_translate]; congr 1; abel
    have hr := MarkedInner.rotate_compose hD.2.1 χ.ω
    refine ⟨t1 + χ.ω.rotate.outerShift (v + -w) + t0, ?_⟩
    rw [ht1, hA', MarkedInner.compose_translate_outer _ (isConnectedSkew_rotate hD).2.1, hr, hS,
      rotate_translate_eq, SkewGluing.translate_translate, SkewGluing.translate_translate]
    congr 1; abel

/-- **`EndpointRestrictionProducer`**, from the steps of `ge:endpoint-splice` between lower FULL
and `ge:eq:endpoint-restriction`. -/
theorem endpointRestrictionProducer_of_steps (L : LandingData) (n : ℕ)
    (hME : EndpointMixedExclusion L n) (hLe : EndpointPeriodLe L n) (hDvd : EndpointPeriodDvd L n)
    (hFr : EndpointFrameOf L n) : EndpointRestrictionProducer L n := by
  intro hy hph h1 h2 χ hχ hT
  have ctx : EndpointLowerChart L n χ := ⟨hy, hph, h1, h2, hχ, hT⟩
  have nl := endpoint_nonline ctx
  have nm := hME χ ctx nl
  have dvd := hDvd χ ctx nl nm (hLe χ ctx nl nm)
  obtain ⟨κ, k1, k2, k3, k4, k5⟩ :=
    endpoint_restriction L n hy hph hχ.1 hχ.2.1 (hFr χ ctx nl nm dvd) dvd
  exact ⟨κ, k1, k2, k3, k4, by rw [k5]; exact dvd⟩

/-- **`ge:endpoint-splice`**, from the steps between lower FULL and `ge:eq:endpoint-restriction`; the
branches `T = S`, `T = S*`, a line outer, the restriction, `ge:eq:endpoint-native`, the fold at
`d ≥ 2` and the literal row cap at `d = 1` are discharged. -/
theorem endpoint_splice_steps' (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n)
    (hME : EndpointMixedExclusion L n) (hLe : EndpointPeriodLe L n) (hDvd : EndpointPeriodDvd L n)
    (hFr : EndpointFrameOf L n) : EndpointSpliceConclusion L :=
  endpoint_splice_producer L n hy hph hJ (endpointRestrictionProducer_of_steps L n hME hLe hDvd hFr)

end SkewRibbonRecognition
