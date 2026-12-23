-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/HnzNonHalf.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/HnzNonHalf.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/HnzNonHalf.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.RecognitionSR

/-!
# `LandingHNonzero` is needed only where some `K_a` is nonzero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: `LandingBranchI` is the
implication `¬ LandingAllKZero L s → LandingPurePG L s t σ`, so the nonvanishing of `H_a` is consumed
only at landings with some `K_a ≠ 0`.  When every `K_a` vanishes the landing is a half-turn pair and
the half-turn gradient equation, which is proved, replaces it.

* `LandingHNonzeroInputK`: `LandingHNonzero L s` at the landings of a branch context with the
  current equality and `¬ LandingAllKZero L s`; implied by `LandingHNonzeroInput`.
* `landingShapesCur_of_HK`, `recognition_combined_curD`: the shapes and `thm:recognition` from it.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- `LandingHNonzero` at the landings of a branch context with the current equality and some
`K_a ≠ 0`. -/
def LandingHNonzeroInputK : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → ∀ s t : ℕ, L.μ.case = .a → L.μ.HasPhases (s : ℤ) (t : ℤ) →
      ¬ LineTail.LandingAllKZero L s → LandingHNonzero L s

theorem landingHNonzeroInputK_of_H (h : LandingHNonzeroInput) : LandingHNonzeroInputK :=
  fun n F H χ ψ L hb hcur s t hca hph _ => h n F H χ ψ L hb hcur s t hca hph

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

theorem landingBranchI_of_branch_HK (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hH : ¬ LineTail.LandingAllKZero L s → LandingHNonzero L s) : LandingBranchI L s t σ :=
  fun hK => landingBranchI_of_branch_H hb hcurE hc hph σ (hH hK) hK

theorem landingShapesCur_of_HK (hH : LandingHNonzeroInputK) : LandingShapesCur where
  ordinaryShape := by
    intro n F H χ ψ L hb hcur hW hca s t hph σ
    have hph0 := hph
    obtain ⟨h1, -, h3, -, -, -⟩ := hph
    have hs : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have ht : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg h3
    have hph' : L.μ.HasPhases ((s.toNat : ℕ) : ℤ) ((t.toNat : ℕ) : ℤ) := by
      rw [hs, ht]; exact Or.inr ⟨hW, hph0⟩
    exact ordinaryShape_of_landing_current hb hcur hca hph' σ
      (landingBranchI_of_branch_HK hb hcur hca hph' σ (hH n F H χ ψ L hb hcur _ _ hca hph'))
  emptyShape := by
    intro n F H χ ψ L hb hcur hW σ
    have hca : L.μ.case = .a := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
    have hph' : L.μ.HasPhases ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := Or.inl ⟨hW, rfl, rfl⟩
    exact ordinaryShape_of_landing_current hb hcur hca hph' σ
      (landingBranchI_of_branch_HK hb hcur hca hph' σ (hH n F H χ ψ L hb hcur _ _ hca hph'))
  mixedShape := by
    intro n F H χ ψ L hb hcur hc hw s t hph σ hσ
    have hph0 := hph
    obtain ⟨h1, -, h3, -, -, -⟩ := hph
    have hs : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have ht : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg h3
    have hph' : L.μ.HasPhases ((s.toNat : ℕ) : ℤ) ((t.toNat : ℕ) : ℤ) := by
      rw [hs, ht]; exact Or.inr ⟨nonempty_of_mixed L.legal (Or.inr hc), hph0⟩
    exact mixedShape_of_current hb hcur hc hph' σ (by rw [hσ, hs])

/-- **`thm:recognition`** with the self-inner reader proved and `LandingHNonzero` asked only where
some `K_a` is nonzero. -/
theorem recognition_combined_curD (hH : LandingHNonzeroInputK)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_of_inputs_lineCur periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt
      (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (ordinaryActiveExit_of_pairsCur (ordinaryActivePairs_of_firstResponse hOF)
      (terminalSigned_of_inputs hS hM) hO (emptyActivePairs_of_firstResponse hEF) hEA
      (ordinaryZeroResponseCur_of_readersLt
        (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
      (selfInner_of_two hPS selfInnerReader_proved))
    (selfInner_of_two hPS selfInnerReader_proved)
    (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (mixedActiveExit_of_firstResponseA hMFA hMCA)

end SkewRibbonRecognition
