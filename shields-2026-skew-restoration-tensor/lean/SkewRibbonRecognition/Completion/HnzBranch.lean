-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/HnzBranch.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/HnzBranch.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/HnzBranch.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.HnzNonHalf

/-!
# The branch (i) input of `ph:gradient`, replacing `LandingHNonzero`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`.  The tree consumes
`LandingHNonzero` only through `landingBranchI_of_branch_H`, i.e. to prove `LandingBranchI`
(`¬ LandingAllKZero L s → LandingPurePG L s t σ`).  When every `K_a` vanishes the landing is a half-turn
pair and the proved half-turn gradient equation applies without `H`.  For some `K_a ≠ 0` the paper
closes pure `PG` by the opposite own field, not by `H`; `H_a ≠ 0` for non-half pairs is stronger than
needed (the coarse pairs with `J_2 = 0` have `K_a ≠ 0`).

* `LandingBranchIInput`: `LandingBranchI L s t σ` at every ordinary or empty landing of a branch
  context with the current equality; produced by `landingBranchI_of_opposite_anti` (or the
  `_rot'` form) from the opposite duality and the opposite `C_GG = 0`.
* `landingBranchIInput_of_HK`: `LandingHNonzeroInputK` implies it.
* `landingShapesCur_of_I`, `recognition_combined_curD'`: the shapes and `thm:recognition` from it.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- `LandingBranchI` at every ordinary or empty landing of a branch context with the current
equality. -/
def LandingBranchIInput : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    CurrentEq L → ∀ s t : ℕ, L.μ.case = .a → L.μ.HasPhases (s : ℤ) (t : ℤ) →
      ∀ σ : Fin (landingRows L).card, LandingBranchI L s t σ

theorem landingBranchIInput_of_HK (h : LandingHNonzeroInputK) : LandingBranchIInput :=
  fun n F H χ ψ L hb hcur s t hca hph σ =>
    landingBranchI_of_branch_HK hb hcur hca hph σ (h n F H χ ψ L hb hcur s t hca hph)

theorem landingShapesCur_of_I (hI : LandingBranchIInput) : LandingShapesCur where
  ordinaryShape := by
    intro n F H χ ψ L hb hcur hW hca s t hph σ
    have hph0 := hph
    obtain ⟨h1, -, h3, -, -, -⟩ := hph
    have hs : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have ht : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg h3
    have hph' : L.μ.HasPhases ((s.toNat : ℕ) : ℤ) ((t.toNat : ℕ) : ℤ) := by
      rw [hs, ht]; exact Or.inr ⟨hW, hph0⟩
    exact ordinaryShape_of_landing_current hb hcur hca hph' σ
      (hI n F H χ ψ L hb hcur _ _ hca hph' σ)
  emptyShape := by
    intro n F H χ ψ L hb hcur hW σ
    have hca : L.μ.case = .a := MarkedInner.IsLegalEmpty.case_a ⟨L.legal, hW⟩
    have hph' : L.μ.HasPhases ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) := Or.inl ⟨hW, rfl, rfl⟩
    exact ordinaryShape_of_landing_current hb hcur hca hph' σ
      (hI n F H χ ψ L hb hcur _ _ hca hph' σ)
  mixedShape := by
    intro n F H χ ψ L hb hcur hc hw s t hph σ hσ
    have hph0 := hph
    obtain ⟨h1, -, h3, -, -, -⟩ := hph
    have hs : ((s.toNat : ℕ) : ℤ) = s := Int.toNat_of_nonneg (by omega)
    have ht : ((t.toNat : ℕ) : ℤ) = t := Int.toNat_of_nonneg h3
    have hph' : L.μ.HasPhases ((s.toNat : ℕ) : ℤ) ((t.toNat : ℕ) : ℤ) := by
      rw [hs, ht]; exact Or.inr ⟨nonempty_of_mixed L.legal (Or.inr hc), hph0⟩
    exact mixedShape_of_current hb hcur hc hph' σ (by rw [hσ, hs])

/-- **`thm:recognition`** with the self-inner reader proved and the `K_a ≠ 0` branch of
`ph:gradient` as the explicit input `LandingBranchIInput`. -/
theorem recognition_combined_curD' (hI : LandingBranchIInput)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_of_inputs_lineCur periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt
      (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_I hI)))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of (landingShapesCur_of_I hI)))
    (ordinaryActiveExit_of_pairsCur (ordinaryActivePairs_of_firstResponse hOF)
      (terminalSigned_of_inputs hS hM) hO (emptyActivePairs_of_firstResponse hEF) hEA
      (ordinaryZeroResponseCur_of_readersLt
        (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_I hI)))
      (selfInner_of_two hPS selfInnerReader_proved))
    (selfInner_of_two hPS selfInnerReader_proved)
    (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of (landingShapesCur_of_I hI)))
    (mixedActiveExit_of_firstResponseA hMFA hMCA)

end SkewRibbonRecognition
