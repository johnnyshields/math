-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/WholeAntitranspose.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/WholeAntitranspose.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/WholeAntitranspose.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.WholeRotation
import SkewGluing.Lines.Mates

/-!
# Whole antitransposition of a chart

Supports `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`: "every transport so far has been a
whole marked rotation, antitransposition with its rebuilt field, or a genuine edge gauge").

`atChart χ` is the antitransposed chart: a nonempty mark is antitransposed with the outer kept
(`MarkedInner.anti`), and the horizontal empty mark is read vertically, which antitransposes the
outer (the edge gauge `shields-2026-skew-gluing.tex#eq:gluing-gauge`,
`compose_emptyMarks_antitranspose`). A proper legal chart
of `F` gives the proper legal chart `atChart χ` of `AT(F)` of the same score
(`atChart_isProperLegal`, `atChart_isChartOf`, `score_atChart`), so source minimality transfers
(`isSourceMinimal_atChart`).  Composition through `atChart χ` is the antitransposition of
composition through `χ` (`atChart_compose`), which carries the prescribed fiber back
(`mainFiber_of_atChart`).

The whole comparison is antitransposed with `originalCharts_at`, `LandingData.anti` (on a nonempty
finer mark) and `branchCtx_at`; the antitransposition takes a case-(b) finer to case (a), which
proves `OrdinaryCaseB`, and `recognition_of_inputs_at` drops that binder.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewRibbonPeriod

/-- The antitransposed chart, with the edge gauge on the empty mark. -/
noncomputable def atChart (χ : Chart) : Chart := by
  classical
  exact if χ.ω.W = ∅ then ⟨antitranspose χ.D, emptyMarkH (antitranspose χ.ω.E)⟩
    else ⟨χ.D, χ.ω.anti⟩

theorem atChart_of_empty {χ : Chart} (h : χ.ω.W = ∅) :
    atChart χ = ⟨antitranspose χ.D, emptyMarkH (antitranspose χ.ω.E)⟩ := by
  unfold atChart; rw [ite_eq_left h]

theorem atChart_of_nonempty {χ : Chart} (h : χ.ω.W.Nonempty) :
    atChart χ = ⟨χ.D, χ.ω.anti⟩ := by
  unfold atChart; rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp h)]

theorem atChart_E {χ : Chart} : (atChart χ).ω.E = antitranspose χ.ω.E := by
  by_cases h : χ.ω.W = ∅
  · rw [atChart_of_empty h]; rfl
  · rw [atChart_of_nonempty (Finset.nonempty_iff_ne_empty.mpr h)]; rfl

theorem atChart_isProperLegal {χ : Chart} (hχ : χ.IsProperLegal) : (atChart χ).IsProperLegal := by
  obtain ⟨hD, hc, hE, hω⟩ := hχ
  by_cases h : χ.ω.W = ∅
  · rw [atChart_of_empty h]
    refine ⟨isConnectedSkew_antitranspose hD, ?_, ?_,
      emptyMarkH_isLegal (isConnectedSkew_antitranspose hω.1.1)⟩
    · change 2 ≤ (antitranspose χ.D).card; rw [card_antitranspose]; exact hc
    · change 2 ≤ (antitranspose χ.ω.E).card; rw [card_antitranspose]; exact hE
  · have hW := Finset.nonempty_iff_ne_empty.mpr h
    rw [atChart_of_nonempty hW]
    refine ⟨hD, hc, ?_, MarkedInner.isLegal_anti hω hW⟩
    change 2 ≤ (antitranspose χ.ω.E).card; rw [card_antitranspose]; exact hE

theorem atChart_parent {χ : Chart} (hχ : χ.IsProperLegal) :
    (atChart χ).parent = antitranspose χ.parent := by
  obtain ⟨hD, -, -, hω⟩ := hχ
  by_cases h : χ.ω.W = ∅
  · rw [atChart_of_empty h]
    have hem := (MarkedInner.IsLegalEmpty.isEmptyMark ⟨hω, h⟩)
    have hω' : χ.ω = emptyMarkH χ.ω.E := MarkedInner.eq_emptyMarkH hem
    change (emptyMarkH (antitranspose χ.ω.E)).compose (antitranspose χ.D) =
      antitranspose (χ.ω.compose χ.D)
    rw [compose_emptyMarks_antitranspose (antitranspose_nonempty_iff.mpr hD.2.1),
      antitranspose_antitranspose, ← emptyMarkH_anti hω.1.1, ← hω']
    exact (MarkedInner.antitranspose_compose_all hD.2.1 fun hm => by
      rw [hω'] at hm; simp [emptyMarkH, AttachCase.IsMixed] at hm).symm
  · rw [atChart_of_nonempty (Finset.nonempty_iff_ne_empty.mpr h)]
    change χ.ω.anti.compose χ.D = antitranspose (χ.ω.compose χ.D)
    by_cases hm : χ.ω.case.IsMixed
    · exact (MarkedInner.antitranspose_compose_mixed_of_isLegal hω hm hD).symm
    · exact (MarkedInner.antitranspose_compose hm hD.2.1).symm

theorem atChart_isChartOf {χ : Chart} (hχ : χ.IsProperLegal) {F : Diagram} (h : χ.IsChartOf F) :
    (atChart χ).IsChartOf (antitranspose F) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨atVec t, by rw [atChart_parent hχ, ← antitranspose_translate]⟩

theorem atChart_width (χ : Chart) : (atChart χ).ω.width = χ.ω.width := by
  by_cases h : χ.ω.W = ∅
  · rw [atChart_of_empty h]
    simp [MarkedInner.width, emptyMarkH, span, contents, h]
  · rw [atChart_of_nonempty (Finset.nonempty_iff_ne_empty.mpr h)]
    exact MarkedInner.width_anti _

theorem score_atChart (χ : Chart) : (atChart χ).score = χ.score := by
  change toLex ((atChart χ).ω.width, span (atChart χ).ω.E) = toLex (χ.ω.width, span χ.ω.E)
  rw [atChart_width χ, atChart_E, span_antitranspose]

theorem isSourceMinimal_atChart {χ : Chart} {F : Diagram} (h : χ.IsSourceMinimal F) :
    (atChart χ).IsSourceMinimal (antitranspose F) := by
  refine ⟨atChart_isProperLegal h.1, atChart_isChartOf h.1 h.2.1, fun χ' h1 h2 => ?_⟩
  have h2' := atChart_isChartOf h1 h2
  rw [antitranspose_antitranspose] at h2'
  have := h.2.2 _ (atChart_isProperLegal h1) h2'
  rw [score_atChart χ'] at this
  rw [score_atChart χ]; exact this

/-- The outer read by `atChart χ` from an outer `A` of `χ`: antitransposed at an empty mark. -/
noncomputable def atOuter (χ : Chart) (A : Diagram) : Diagram := by
  classical
  exact if χ.ω.W = ∅ then antitranspose A else A

theorem atOuter_atOuter (χ : Chart) (A : Diagram) : atOuter χ (atOuter χ A) = A := by
  unfold atOuter; split_ifs <;> simp [antitranspose_antitranspose]

theorem atOuter_conn (χ : Chart) {A : Diagram} (h : IsConnectedSkew A) :
    IsConnectedSkew (atOuter χ A) := by
  unfold atOuter; split_ifs
  · exact isConnectedSkew_antitranspose h
  · exact h

theorem atOuter_card (χ : Chart) (A : Diagram) : (atOuter χ A).card = A.card := by
  unfold atOuter; split_ifs
  · exact card_antitranspose A
  · rfl

theorem atChart_D (χ : Chart) : (atChart χ).D = atOuter χ χ.D := by
  unfold atChart atOuter; split_ifs <;> rfl

/-- Composition through `atChart χ` is the antitransposition of composition through `χ`. -/
theorem atChart_compose {χ : Chart} (hω : χ.ω.IsLegal) {A : Diagram} (hA : IsConnectedSkew A) :
    (atChart χ).ω.compose (atOuter χ A) = antitranspose (χ.ω.compose A) := by
  by_cases h : χ.ω.W = ∅
  · have hem := (MarkedInner.IsLegalEmpty.isEmptyMark ⟨hω, h⟩)
    have hω' : χ.ω = emptyMarkH χ.ω.E := MarkedInner.eq_emptyMarkH hem
    rw [atChart_of_empty h]
    change (emptyMarkH (antitranspose χ.ω.E)).compose (atOuter χ A) = _
    unfold atOuter; rw [ite_eq_left h]
    rw [compose_emptyMarks_antitranspose (antitranspose_nonempty_iff.mpr hA.2.1),
      antitranspose_antitranspose, ← emptyMarkH_anti hω.1.1, ← hω']
    exact (MarkedInner.antitranspose_compose_all hA.2.1 fun hm => by
      rw [hω'] at hm; simp [emptyMarkH, AttachCase.IsMixed] at hm).symm
  · rw [atChart_of_nonempty (Finset.nonempty_iff_ne_empty.mpr h)]
    change χ.ω.anti.compose (atOuter χ A) = _
    unfold atOuter; rw [ite_eq_right h]
    by_cases hm : χ.ω.case.IsMixed
    · exact (MarkedInner.antitranspose_compose_mixed_of_isLegal hω hm hA).symm
    · exact (MarkedInner.antitranspose_compose hm hA.2.1).symm

theorem cellSchur_atOuter (χ : Chart) (A : Diagram) :
    cellSchur (atOuter χ A) = cellSchur (atOuter χ χ.D) ↔ cellSchur A = cellSchur χ.D := by
  unfold atOuter; split_ifs
  · rw [cellSchur_antitranspose, cellSchur_antitranspose]
    exact schurInvolution_involutive.injective.eq_iff
  · rfl

theorem antitranspose_rotate (C : Diagram) :
    antitranspose (SkewGluing.rotate C) = SkewGluing.rotate (antitranspose C) := by
  ext y
  simp only [mem_rotate, mem_antitranspose']
  simp [atVec]

/-- The prescribed fiber of the antitransposed pair is the antitransposition of the prescribed
fiber. -/
theorem mainFiber_of_atChart {H : Diagram} {χ : Chart} (hχ : χ.IsProperLegal)
    (h : MainFiber (antitranspose H) (atChart χ)) : MainFiber H χ := by
  have hω := hχ.2.2.2
  obtain ⟨F', ⟨A, hA, hc, hQ, hF⟩, t, hFt⟩ := h
  rw [atChart_D] at hQ
  have hH : ∀ X : Diagram, antitranspose H = translate t (antitranspose X) →
      H = translate (atVec t) X := by
    intro X hX
    have := congrArg antitranspose hX
    rwa [antitranspose_antitranspose, antitranspose_translate, antitranspose_antitranspose] at this
  rcases hF with rfl | rfl
  · set B := atOuter χ A
    have hB : IsConnectedSkew B := atOuter_conn χ hA
    have e : (atChart χ).ω.compose A = antitranspose (χ.ω.compose B) := by
      rw [← atChart_compose hω hB, atOuter_atOuter]
    refine ⟨χ.ω.compose B, ⟨B, hB, by rw [atOuter_card]; exact hc, ?_, Or.inl rfl⟩, atVec t,
      hH _ (by rw [hFt, e])⟩
    rw [← cellSchur_atOuter, atOuter_atOuter]; exact hQ
  · set A' := SkewGluing.rotate A
    have hA' : IsConnectedSkew A' := isConnectedSkew_rotate hA
    set B := atOuter χ A'
    have hB : IsConnectedSkew B := atOuter_conn χ hA'
    have e1 : (atChart χ).ω.rotate.compose A = SkewGluing.rotate ((atChart χ).ω.compose A') := by
      have := MarkedInner.rotate_compose hA'.2.1 (atChart χ).ω
      rwa [SkewGluing.rotate_rotate] at this
    have e2 : (atChart χ).ω.compose A' = antitranspose (χ.ω.compose B) := by
      rw [← atChart_compose hω hB, atOuter_atOuter]
    have e3 : χ.ω.rotate.compose (SkewGluing.rotate B) =
        SkewGluing.rotate (χ.ω.compose B) := MarkedInner.rotate_compose hB.2.1 χ.ω
    refine ⟨χ.ω.rotate.compose (SkewGluing.rotate B),
      ⟨SkewGluing.rotate B, isConnectedSkew_rotate hB,
      by rw [SkewGluing.Chart.card_rotate, atOuter_card, SkewGluing.Chart.card_rotate]; exact hc,
      ?_, Or.inr rfl⟩, atVec t, hH _ ?_⟩
    · rw [cellSchur_rotate, ← cellSchur_atOuter, atOuter_atOuter, cellSchur_rotate]; exact hQ
    · rw [hFt, e1, e2, e3, antitranspose_rotate]

theorem period_atChart {χ : Chart} (hχ : χ.IsProperLegal) : (atChart χ).period = χ.period := by
  have hω := hχ.2.2.2
  by_cases h : χ.ω.W = ∅
  · have hω' : χ.ω = emptyMarkH χ.ω.E :=
      MarkedInner.eq_emptyMarkH (MarkedInner.IsLegalEmpty.isEmptyMark ⟨hω, h⟩)
    rw [atChart_of_empty h]
    change (emptyMarkH (antitranspose χ.ω.E)).period = χ.ω.period
    rw [OrdinaryFold.emptyMarkH_period (isConnectedSkew_antitranspose hω.1.1), span_antitranspose,
      hω', OrdinaryFold.emptyMarkH_period hω.1.1]
    rfl
  · rw [atChart_of_nonempty (Finset.nonempty_iff_ne_empty.mpr h)]
    exact MarkedInner.period_anti χ.ω

theorem isRibbon_antitranspose {D : Diagram} (h : IsRibbon D) : IsRibbon (antitranspose D) :=
  ⟨isConnectedSkew_antitranspose h.1, by rw [card_antitranspose, span_antitranspose]; exact h.2⟩

theorem isRibbon_atOuter (χ : Chart) {D : Diagram} (h : IsRibbon D) : IsRibbon (atOuter χ D) := by
  unfold atOuter; split_ifs
  · exact isRibbon_antitranspose h
  · exact h

theorem isColumnDiagram_antitranspose {E : Diagram} (hrow : IsRowDiagram E) :
    IsColumnDiagram (antitranspose E) := by
  obtain ⟨r, hr⟩ := hrow
  refine ⟨-r, fun x hx => ?_⟩
  have := hr _ (mem_antitranspose'.mp hx)
  simp only [atVec] at this
  omega

theorem lineDiagram_antitranspose {E : Diagram} (h : IsRowDiagram E ∨ IsColumnDiagram E) :
    IsRowDiagram (antitranspose E) ∨ IsColumnDiagram (antitranspose E) := by
  rcases h with h | h
  · exact Or.inr (isColumnDiagram_antitranspose h)
  · exact Or.inl (isRowDiagram_antitranspose h)

theorem originalCharts_at {n : ℕ} {F H : Diagram} {χ ψ : Chart} (h : OriginalCharts n F H χ ψ) :
    OriginalCharts n (antitranspose F) (antitranspose H) (atChart χ) (atChart ψ) where
  joint := h.joint
  area := by rw [card_antitranspose, h.area]
  schur := by rw [cellSchur_antitranspose, cellSchur_antitranspose, h.schur]
  minF := isSourceMinimal_atChart h.minF
  minH := isSourceMinimal_atChart h.minH
  ribbon := by rw [atChart_D]; exact isRibbon_atOuter χ h.ribbon
  noLine := by
    rintro G ⟨hG, hGs⟩ ⟨χ'', h1, h2, h3⟩
    refine h.noLine (antitranspose G) ⟨isConnectedSkew_antitranspose hG, ?_⟩
      ⟨atChart χ'', atChart_isProperLegal h1, atChart_isChartOf h1 h2, ?_⟩
    · rw [cellSchur_antitranspose, hGs, cellSchur_antitranspose,
        schurInvolution_involutive]
    · rw [atChart_E]; exact lineDiagram_antitranspose h3
  periods := by rw [period_atChart h.properF, period_atChart h.properH]; exact h.periods

namespace Comparison.LandingData

/-- The whole antitransposition of a landing on a nonempty finer mark: the outers are kept. -/
noncomputable def anti (L : LandingData) (hW : L.μ.W.Nonempty) : LandingData where
  μ := L.μ.anti
  V := L.V
  V' := L.V'
  w := L.w
  legal := MarkedInner.isLegal_anti L.legal hW
  connV := L.connV
  connV' := L.connV'
  span_ge := L.span_ge
  span_eq := L.span_eq
  schur_eq := L.schur_eq
  ne := L.ne
  minimal := by
    have h := isSourceMinimal_atChart L.minimal
    have e : atChart ⟨L.V, L.μ⟩ = ⟨L.V, L.μ.anti⟩ := atChart_of_nonempty hW
    have p := atChart_parent L.minimal.1
    rw [e] at h p
    change _ = antitranspose (L.μ.compose L.V) at p
    change (⟨L.V, L.μ.anti⟩ : Chart).IsSourceMinimal (L.μ.anti.compose L.V)
    rw [show L.μ.anti.compose L.V = antitranspose (L.μ.compose L.V) from p]
    exact h
  w_lt := by rw [MarkedInner.period_anti]; exact L.w_lt
  w_ne := by rw [MarkedInner.width_anti]; exact L.w_ne

theorem anti_E (L : LandingData) (hW : L.μ.W.Nonempty) :
    (L.anti hW).E = antitranspose L.E := by
  have := atChart_compose (χ := ⟨L.V, L.μ⟩) L.legal L.connV
  rw [atChart_of_nonempty hW] at this
  unfold atOuter at this; rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp hW)] at this
  exact this

theorem anti_U (L : LandingData) (hW : L.μ.W.Nonempty) :
    (L.anti hW).U = antitranspose L.U := by
  have := atChart_compose (χ := ⟨L.V', L.μ⟩) L.legal L.connV'
  rw [atChart_of_nonempty hW] at this
  unfold atOuter at this; rw [ite_eq_right (Finset.nonempty_iff_ne_empty.mp hW)] at this
  exact this

end Comparison.LandingData

theorem atChart_rotate_E (ψ : Chart) :
    (atChart ψ).rotate.ω.E = antitranspose ψ.rotate.ω.E := by
  change SkewGluing.rotate (atChart ψ).ω.E = antitranspose (SkewGluing.rotate ψ.ω.E)
  rw [atChart_E, antitranspose_rotate]

open Comparison in
theorem branchCtx_at {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (h : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) :
    BranchCtx n (antitranspose F) (antitranspose H) (atChart χ) (atChart ψ) (L.anti hW) := by
  obtain ⟨h1, h2, ⟨hr, hw⟩, h4, ⟨b, ⟨t, ht⟩, ⟨t', ht'⟩, hwid⟩, h6⟩ := h
  refine ⟨originalCharts_at h1, ?_, ⟨?_, ?_⟩, ?_, ⟨b, ⟨atVec t, ?_⟩, ⟨atVec t', ?_⟩, ?_⟩, ?_⟩
  · rw [period_atChart h1.properF, period_atChart h1.properH]; exact h2
  · rw [atChart_D]; exact isRibbon_atOuter ψ hr
  · rw [atChart_width, atChart_width]; exact hw
  · intro hl
    refine h4 ?_
    have := lineDiagram_antitranspose hl
    change IsRowDiagram (antitranspose (antitranspose L.μ.E)) ∨
      IsColumnDiagram (antitranspose (antitranspose L.μ.E)) at this
    rwa [antitranspose_antitranspose] at this
  · rw [LandingData.anti_E, ht, antitranspose_translate, atChart_E]
  · rw [LandingData.anti_U, ht', antitranspose_translate]
    cases b
    · simp only [Bool.false_eq_true, ite_false]; rw [atChart_E]
    · simp only [ite_true]; rw [atChart_rotate_E]
  · rw [atChart_width]; exact hwid
  · rw [LandingData.anti_E, card_antitranspose]; exact h6

/-- **Case (b) by antitransposition.** -/
theorem ordinaryCaseB : OrdinaryCaseB := by
  intro ha n F H χ ψ L hc hW hcb
  refine mainFiber_of_atChart hc.1.properF
    (ha n _ _ _ _ (L.anti hW) (branchCtx_at hc hW) (antitranspose_nonempty_iff.mpr hW) ?_)
  change L.μ.case.anti = .a
  rw [hcb]; rfl

/-- **`thm:recognition`**, with `MixedCaseC` and `OrdinaryCaseB` discharged. -/
theorem recognition_of_inputs_at (hp : PeriodRigidity) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) (act : Comparison.LandingData → Prop)
    (hZ : OrdinaryZeroResponse act) (hZE : EmptyZeroResponse act) (hA : OrdinaryActiveExit act)
    (hNC : NativeCycles) (hPR : PrimitiveReflection) (hS : SelfInner)
    (hME : MixedEmptyUpper) (hMZ : MixedZeroResponse act) (hMA : MixedActiveExit act) :
    Recognition :=
  recognition_of_inputs_rotated hp hW hB hL act hZ hZE hA hNC hPR ordinaryCaseB hS hME hMZ hMA

end SkewRibbonRecognition
