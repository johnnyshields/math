-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/LandingBranchProducer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/LandingBranchProducer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/LandingBranchProducer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingBaselineProducer
import SkewRibbonRecognition.Completion.BranchInputs
import SkewRibbonRecognition.Completion.LineDeckNoCur
import SkewRibbonRecognition.Completion.LineDeckHalfGrad

/-!
# Baseline hypotheses and their consumers from the branch context

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:landing`, `ph:ordinary-baseline`: the
original mark of a landing in the branch context, and the consumers of `EmptyBaselineHyp` stated
over the branch context, the current equality `ph:current` and the phases alone.

* `originalMark_of_branch`: the original upper mark of a landing.
* `baselineHyp_of_current`: `BaselineHyp` at `0 < δ`.
* `landingGG_zero_of_current`, `ordinaryShape_of_landing_current`: the consumers of
  `landingGG_zero_first` and `ordinaryShape_of_landing_nr` with the baseline data produced.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **The original mark of a landing in the branch context**: the mark of the original chart `χ`,
translated onto the source `E`. -/
theorem nonempty_originalMark_of_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hc : BranchCtx n F H χ ψ L) : Nonempty (OriginalMark L) := by
  obtain ⟨-, ⟨t, hE⟩, -, hw⟩ := hc.2.2.2.2.1
  exact ⟨⟨χ.ω.translate t, MarkedInner.isLegal_translate t hc.1.properF.2.2.2,
    by rw [MarkedInner.translate_E, hE], by rw [MarkedInner.width_translate, hw]⟩⟩

/-- A chosen original mark of a landing in the branch context. -/
noncomputable def originalMark_of_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} (hc : BranchCtx n F H χ ψ L) : OriginalMark L :=
  (nonempty_originalMark_of_branch hc).some

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

/-- **The denominator block of the first matrix** from the branch context, the current equality
and the phases. -/
theorem landingGG_zero_of_current (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) (σ : Fin (landingRows L).card) :
    ∀ g g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') = 0 :=
  landingGG_zero_first
    (emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph) σ

/-- **`OrdinaryShape` at an ordinary or empty landing** from the branch context, the current
equality and the phases. -/
theorem ordinaryShape_of_landing_current (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) (σ : Fin (landingRows L).card)
    (hI : LandingBranchI L s t σ) : OrdinaryShape L s t σ :=
  ordinaryShape_of_landing_nr
    (emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph)
    (by unfold baseTau; split_ifs <;> omega) σ hI

/-- **`BaselineHyp`** at a positive offset. -/
noncomputable def baselineHyp_of_current (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) (hδ : 0 < L.δ) :
    BaselineHyp L s t L.μ.period.toNat L.μ.width (natRows L) (natCols L t)
      (landingQ L) (baseBeta L s) (baseTau L s) :=
  let E := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph
  ⟨E.o, E.hcurE, E.hc, E.hph, E.hr, E.hv, E.hBinj, E.hCinj, E.hρ, E.hκ, E.hBset, E.hCset,
    E.hlo, hδ, E.hQ, E.hβ, E.hQβ, E.hsβ⟩

theorem baseTau_le_one (L : LandingData) (s : ℕ) : baseTau L s ≤ 1 := by
  unfold baseTau; split_ifs <;> omega

/-- **Every consumer of the baseline hypotheses** at the native lists is discharged by the
produced data: a statement quantified over `Q β τ` and `EmptyBaselineHyp` with `τ ≤ 1` holds as
soon as the original mark and the current equality are in hand. -/
theorem baseline_consumer_of_current (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases s t) {P : Prop}
    (h : ∀ Q β τ : ℕ, τ ≤ 1 →
      EmptyBaselineHyp L s t L.μ.period.toNat L.μ.width (natRows L) (natCols L t) Q β τ → P) :
    P :=
  h _ _ _ (baseTau_le_one L s)
    (emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph)

end SkewRibbonRecognition
