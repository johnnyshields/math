-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/WholeRotation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/WholeRotation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/WholeRotation.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.BranchInputs
import SkewRibbonRecognition.Reduction.ProbeFinish
import SkewRibbonRecognition.Completion.Branches

/-!
# Whole rotation of the comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Completion of marked-factor
recognition" (`sec:completion`, proof of `thm:recognition`, "Mixed finers: normalize to case (d)
by whole rotation").

Rotating both original parents, both original charts and the whole landing (`LandingData.rotate`)
preserves every hypothesis of the comparison (`BranchCtx.rotate`), and the prescribed fiber of the
rotated pair is the rotation of the prescribed fiber (`mainFiber_of_rotate`).  The rotation takes a
case-(c) finer to case (d), which proves `MixedCaseC`; `recognition_of_inputs_rotated` is
`recognition_of_inputs` without that binder.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewRibbonPeriod SkewRibbonRecognition.Comparison

namespace Chart

theorem isChartOf_rotate {χ : Chart} (hχ : χ.IsProperLegal) {F : Diagram} (h : χ.IsChartOf F) :
    χ.rotate.IsChartOf (SkewGluing.rotate F) := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨-t, by rw [rotate_translate_eq, SkewGluing.Chart.parent_rotate hχ]⟩

theorem score_rotate (χ : Chart) : χ.rotate.score = χ.score := by
  change toLex (χ.ω.rotate.width, span (SkewGluing.rotate χ.ω.E)) = toLex (χ.ω.width, span χ.ω.E)
  rw [MarkedInner.width_rotate, span_rotate]

theorem isSourceMinimal_rotate {χ : Chart} {F : Diagram} (h : χ.IsSourceMinimal F) :
    χ.rotate.IsSourceMinimal (SkewGluing.rotate F) := by
  refine ⟨h.1.rotate, isChartOf_rotate h.1 h.2.1, fun χ' h1 h2 => ?_⟩
  have := h.2.2 χ'.rotate h1.rotate (by
    have := isChartOf_rotate h1 h2; rwa [SkewGluing.rotate_rotate] at this)
  rw [score_rotate] at this; rw [score_rotate]; exact this

end Chart

theorem originalCharts_rotate {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) :
    OriginalCharts n (SkewGluing.rotate F) (SkewGluing.rotate H) χ.rotate ψ.rotate where
  joint := h.joint
  area := by rw [SkewGluing.Chart.card_rotate, h.area]
  schur := by rw [cellSchur_rotate, cellSchur_rotate, h.schur]
  minF := Chart.isSourceMinimal_rotate h.minF
  minH := Chart.isSourceMinimal_rotate h.minH
  ribbon := MN.isRibbon_rotate.mpr h.ribbon
  noLine := by rw [cellSchur_rotate]; exact h.noLine
  periods := h.periods

theorem not_lineInner_rotate {μ : MarkedInner} (h : ¬ LineInner μ) : ¬ LineInner μ.rotate := by
  rintro (⟨r, hr⟩ | ⟨c, hc⟩)
  · refine h (Or.inl ⟨-r, fun x hx => ?_⟩)
    have := hr (-x) (by rw [MarkedInner.rotate_E, mem_rotate, neg_neg]; exact hx)
    simp at this; omega
  · refine h (Or.inr ⟨-c, fun x hx => ?_⟩)
    have := hc (-x) (by rw [MarkedInner.rotate_E, mem_rotate, neg_neg]; exact hx)
    simp at this; omega

namespace Comparison.LandingData

/-- The whole rotation of a landing: the finer mark and both coarse factors rotate. -/
noncomputable def rotate (L : LandingData) : LandingData where
  μ := L.μ.rotate
  V := SkewGluing.rotate L.V
  V' := SkewGluing.rotate L.V'
  w := L.w
  legal := MarkedInner.isLegal_rotate L.legal
  connV := isConnectedSkew_rotate L.connV
  connV' := isConnectedSkew_rotate L.connV'
  span_ge := by rw [span_rotate]; exact L.span_ge
  span_eq := by rw [span_rotate, span_rotate]; exact L.span_eq
  schur_eq := by rw [cellSchur_rotate, cellSchur_rotate]; exact L.schur_eq
  ne := fun t h => L.ne (-t) (by
    have := congrArg SkewGluing.rotate h
    rwa [SkewGluing.rotate_rotate, rotate_translate_eq, SkewGluing.rotate_rotate] at this)
  minimal := by
    have := Chart.isSourceMinimal_rotate L.minimal
    rwa [← MarkedInner.rotate_compose L.connV.2.1] at this
  w_lt := L.w_lt
  w_ne := by rw [MarkedInner.width_rotate]; exact L.w_ne

theorem rotate_E (L : LandingData) : L.rotate.E = SkewGluing.rotate L.E :=
  MarkedInner.rotate_compose L.connV.2.1 L.μ

theorem rotate_U (L : LandingData) : L.rotate.U = SkewGluing.rotate L.U :=
  MarkedInner.rotate_compose L.connV'.2.1 L.μ

end Comparison.LandingData

theorem branchCtx_rotate {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (h : BranchCtx n F H χ ψ L) :
    BranchCtx n (SkewGluing.rotate F) (SkewGluing.rotate H) χ.rotate ψ.rotate L.rotate := by
  obtain ⟨h1, h2, ⟨hr, hw⟩, h4, ⟨b, ⟨t, ht⟩, ⟨t', ht'⟩, hwid⟩, h6⟩ := h
  refine ⟨originalCharts_rotate h1, h2, ⟨MN.isRibbon_rotate.mpr hr, ?_⟩, not_lineInner_rotate h4,
    ⟨b, ⟨-t, ?_⟩, ⟨-t', ?_⟩, ?_⟩, ?_⟩
  · change χ.ω.rotate.width = ψ.ω.rotate.width
    rw [MarkedInner.width_rotate, MarkedInner.width_rotate]; exact hw
  · rw [LandingData.rotate_E, ht, rotate_translate_eq]; rfl
  · rw [LandingData.rotate_U, ht', rotate_translate_eq]
    cases b <;> rfl
  · change χ.ω.rotate.width = L.w
    rw [MarkedInner.width_rotate]; exact hwid
  · rw [LandingData.rotate_E, SkewGluing.Chart.card_rotate]; exact h6

/-- The prescribed fiber of the rotated pair is the rotation of the prescribed fiber. -/
theorem mainFiber_of_rotate {H : Diagram} {χ : Chart}
    (h : MainFiber (SkewGluing.rotate H) χ.rotate) : MainFiber H χ := by
  unfold MainFiber at h ⊢
  change SkewGluing.rotate H ∈ fiberClass cellSchur χ.ω.rotate (cellSchur (SkewGluing.rotate χ.D))
    at h
  rw [fiberClass_rotate, cellSchur_rotate] at h
  obtain ⟨F', ⟨A, hA, hc, hQ, hF⟩, t, hFt⟩ := h
  have hH : H = translate (-t) (SkewGluing.rotate F') := by
    rw [← rotate_translate_eq, ← hFt, SkewGluing.rotate_rotate]
  refine ⟨SkewGluing.rotate F', ⟨SkewGluing.rotate A, isConnectedSkew_rotate hA,
    by rw [SkewGluing.Chart.card_rotate]; exact hc, by rw [cellSchur_rotate]; exact hQ, ?_⟩, -t, hH⟩
  rcases hF with rfl | rfl
  · exact Or.inr (MarkedInner.rotate_compose hA.2.1 χ.ω).symm
  · left
    have := MarkedInner.rotate_compose hA.2.1 χ.ω.rotate
    rw [MarkedInner.rotate_rotate] at this
    exact this.symm

/-- **Case (c) by whole rotation.** -/
theorem mixedCaseC : MixedCaseC := by
  intro hd n F H χ ψ L hc hcc
  refine mainFiber_of_rotate (hd n _ _ _ _ L.rotate (branchCtx_rotate hc) ?_)
  change L.μ.case.rotate = .d
  rw [hcc]; rfl

/-- **`thm:recognition`**, with `MixedCaseC` discharged. -/
theorem recognition_of_inputs_rotated (hp : PeriodRigidity) (hW : RtWide) (hB : RtBoundary)
    (hL : RtLineFiner) (act : LandingData → Prop)
    (hZ : OrdinaryZeroResponse act) (hZE : EmptyZeroResponse act) (hA : OrdinaryActiveExit act)
    (hNC : NativeCycles) (hPR : PrimitiveReflection) (hOB : OrdinaryCaseB) (hS : SelfInner)
    (hME : MixedEmptyUpper) (hMZ : MixedZeroResponse act) (hMA : MixedActiveExit act) :
    Recognition :=
  recognition_of_inputs hp hW hB hL act hZ hZE hA hNC hPR hOB hS hME mixedCaseC hMZ hMA

end SkewRibbonRecognition
