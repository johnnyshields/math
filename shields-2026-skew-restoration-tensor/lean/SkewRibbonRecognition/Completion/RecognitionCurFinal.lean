-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/RecognitionCurFinal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/RecognitionCurFinal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/RecognitionCurFinal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.RecognitionCur
import SkewRibbonRecognition.Completion.LineDeckPPZero
import SkewRibbonRecognition.Completion.LandingBranchProducer
import SkewRibbonRecognition.Completion.ActiveInterface

/-!
# `thm:recognition` from the ten remaining inputs and `LandingHNonzero`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:current`, `ph:first-response`,
`ph:finite-block`: at a landing of a branch context with the current equality, the three
finite-block shapes follow from `LandingHNonzero` (the numerator block of the first matrix
vanishes under it, `landingBranchI_of_H`) and from `mixedShape_of_current`.

* `LandingHNonzeroInput`: `LandingHNonzero L s` at every ordinary or empty landing of a branch
  context with the current equality; an open input, not proved.
* `landingBranchI_of_branch_H`, `landingShapesCur_of_H`, `recognition_combined_cur`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **The open input `LandingHNonzero`**, at every ordinary or empty landing of a branch context
with the current equality. -/
def LandingHNonzeroInput : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → ∀ s t : ℕ, L.μ.case = .a → L.μ.HasPhases (s : ℤ) (t : ℤ) → LandingHNonzero L s

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

/-- **`LandingBranchI` from `LandingHNonzero`** at a landing of a branch context. -/
theorem landingBranchI_of_branch_H (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hH : LandingHNonzero L s) : LandingBranchI L s t σ := by
  have Hb := emptyBaselineHyp_of_current (originalMark_of_branch hb) hcurE hc hph
  have nl := natListFacts hc hph
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hcur := landingWaveCurrents_of_first Hb μ hfirst
  have d := wholeData_ordinary_landing Hb.o hc hph μ hμ hfirst hcur
  have hk := fineKilling_ordinary_landing Hb.o hc hph μ hμ hfirst hcur
  exact landingBranchI_of_H (B₀ := natRows L) (C₀ := natCols L t) Hb rfl (Nat.zero_le _) σ nl.hB nl.hC d hk
    (fun a _ haM g => denWaveCurrent_of_empty L Hb g a haM) hH

/-- **The three finite-block shapes** from `LandingHNonzero` and the current equality. -/
theorem landingShapesCur_of_H (hH : LandingHNonzeroInput) : LandingShapesCur where
  ordinaryShape := by
    intro n F H χ ψ L hb hcur hW hca s t hph σ
    have hph0 := hph
    obtain ⟨h1, -, h3, -, -, -⟩ := hph
    have hs : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have ht : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg h3
    have hph' : L.μ.HasPhases ((s.toNat : ℕ) : ℤ) ((t.toNat : ℕ) : ℤ) := by
      rw [hs, ht]; exact Or.inr ⟨hW, hph0⟩
    exact ordinaryShape_of_landing_current hb hcur hca hph' σ
      (landingBranchI_of_branch_H hb hcur hca hph' σ (hH n F H χ ψ L hb hcur _ _ hca hph'))
  emptyShape := by
    intro n F H χ ψ L hb hcur hW σ
    have hca : L.μ.case = .a := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
    have hph' : L.μ.HasPhases ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := Or.inl ⟨hW, rfl, rfl⟩
    exact ordinaryShape_of_landing_current hb hcur hca hph' σ
      (landingBranchI_of_branch_H hb hcur hca hph' σ (hH n F H χ ψ L hb hcur _ _ hca hph'))
  mixedShape := by
    intro n F H χ ψ L hb hcur hc hw s t hph σ hσ
    have hph0 := hph
    obtain ⟨h1, -, h3, -, -, -⟩ := hph
    have hs : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have ht : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg h3
    have hph' : L.μ.HasPhases ((s.toNat : ℕ) : ℤ) ((t.toNat : ℕ) : ℤ) := by
      rw [hs, ht]; exact Or.inr ⟨nonempty_of_mixed L.legal (Or.inr hc), hph0⟩
    exact mixedShape_of_current hb hcur hc hph' σ (by rw [hσ, hs])

/-- **`thm:recognition`** from the ten remaining inputs and `LandingHNonzero`. -/
theorem recognition_combined_cur (hH : LandingHNonzeroInput)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_pairs_siLtCur periodRigidity (lineFinerCoarse_of_companion lineRowCompanion_proved)
    (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_H hH))
    (emptyZeroReadersCoreCur_of (landingShapesCur_of_H hH))
    (ordinaryActivePairs_of_firstResponse hOF) (terminalSigned_of_inputs hS hM) hO
    (emptyActivePairs_of_firstResponse hEF) hEA (selfInner_of_two hPS hSR) mixedEmptyReader_proved
    (mixedZeroReadersCoreCur_of (landingShapesCur_of_H hH)) (mixedActivePairs_of_firstResponse hMF) hMC

/-- **`thm:recognition`** with the mixed active exit read through the active-pair statements
`MixedFirstResponseA` and `MixedPrivateChildrenA` (`ActiveGGAt` ties the private pair to a nonzero
`GG` entry). -/
theorem recognition_combined_curA (hH : LandingHNonzeroInput)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_of_inputs_lineCur periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_H hH)))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of (landingShapesCur_of_H hH)))
    (ordinaryActiveExit_of_pairsCur (ordinaryActivePairs_of_firstResponse hOF)
      (terminalSigned_of_inputs hS hM) hO (emptyActivePairs_of_firstResponse hEF) hEA
      (ordinaryZeroResponseCur_of_readersLt
        (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_H hH))) (selfInner_of_two hPS hSR))
    (selfInner_of_two hPS hSR) (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of (landingShapesCur_of_H hH)))
    (mixedActiveExit_of_firstResponseA hMFA hMCA)

end SkewRibbonRecognition
