-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/RecognitionFinalResiduals.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/RecognitionFinalResiduals.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/RecognitionFinalResiduals.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.RecognitionFinal
import SkewRibbonRecognition.Children.MixedFirstResponseOff
import SkewRibbonRecognition.Children.MixedHTOff
import SkewRibbonRecognition.Children.MixedResidualsOff
import SkewRibbonRecognition.Children.OrdinaryPsiNontrivial
import SkewRibbonRecognition.Children.MixedUpperEndpointOff

/-!
# The final headline from named residuals

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`.  `recognition_final` with
the two guarded mixed inputs replaced by their named residual statements.

Remaining hypotheses: `OrdinaryMarkCofactorEqNontrivial`, `OrdinaryActiveWeight`, `OrdinaryTerminalPair`,
`LandingHNonzeroInputK`, `MixedUpperEndpointOff`, `PrincipalStar` (the endpoint layers), and for the
mixed branch `PrivateAtActiveNegOff`, `MixedCF0InputOff`, `MixedRowsOnLineOff`,
`MixedFirstInterceptExcludedOff`, `MixedPointCofaceIdentityOff`; every one is guarded by
`¬ MainFiber H χ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonPeriod Endpoints

/-- **`thm:recognition`** with the mixed-branch inputs guarded by `¬ MainFiber H χ`.  Residual risk:
`LandingHNonzeroInputK` is stated at every branch context; its premise `CurrentEq L` is a property of
the landing alone, and no falsifier at a main-fiber context is known, but it is not guarded. -/
theorem recognition_final'' (hΨ0 : OrdinaryMarkCofactorEqNontrivial)
    (hAW : OrdinaryActiveWeight) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (hM : MixedUpperEndpointOff) (hPS : PrincipalStar)
    (hGate : PrivateAtActiveNegOff) (hCF0 : MixedCF0InputOff)
    (hRow : MixedRowsOnLineOff) (hI : MixedFirstInterceptExcludedOff)
    (hP : MixedPointCofaceIdentityOff) : Recognition :=
  have hΨ := ordinaryMarkCofactorEq_of_nontrivial hΨ0
  recognition_of_inputs_lineCurB periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt
      (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (ordinaryActiveExitCur_of_pairsO
      (ordinaryActivePairsCur_of
        (ordinaryFirstResponseCur_of_three hΨ hAW ordinaryClockFree_proved hTP))
      (terminalSignedOff_of_inputs_off (endpointSpliceScalarOff_of_star_off hPS hM) hM)
      (ordinaryAmplifiedCur_of (ordinaryTwoCopyPairCur_of hΨ))
      (emptyActivePairsCur_of emptyPSide_proved)
      (emptyAmplifiedCur_of empty_twoCopy_pair_cur)
      (ordinaryZeroResponseCur_of_readersLt
        (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
      (landingShapesCur_of_HK hH) (selfInner_of_two hPS selfInnerReader_proved))
    (selfInner_of_two hPS selfInnerReader_proved)
    (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (mixedActiveExit_of_firstResponseAO (mixedFirstResponseAOff_of_residuals hGate hCF0)
      (mixedPrivateChildrenAOff_of_halfTurn (mixedPrivateChildrenHTOff_of_residuals hRow
        (fun {n F H χ ψ L s t} σ a _ hb hmf hc hHT hph hσ ha1 ha2 ha3 ha4 _ =>
          hI n F H χ ψ L s t σ a hb hmf hc hHT hph hσ ha1 ha2 ha3 ha4) hP)))

end SkewRibbonRecognition
