-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ToepRecognitionCurE.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ToepRecognitionCurE.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ToepRecognitionCurE.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.HnzNonHalf
import SkewRibbonRecognition.Completion.RecognitionCurHO
import SkewRibbonRecognition.Cofaces.EmptyToepPair

/-!
# `thm:recognition` with the empty two-copy equation proved

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`: the assembly of
`recognition_combined_curD` with the amplified comparison taken at landings with the current
equality, where the empty case is discharged by `empty_twoCopy_pair_cur`.  The inputs left are the
ordinary amplified comparison at such landings, and the first-response and mixed hypotheses.

* `recognition_combined_curE`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison SkewRibbonPeriod

/-- **`thm:recognition`**: `recognition_combined_curD` with the empty amplified comparison
discharged. -/
theorem recognition_combined_curE (hH : LandingHNonzeroInputK)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplifiedCur) (hEF : EmptyFirstResponse) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_of_inputs_lineCurB periodRigidity lineFinerGcd
    (lineFinerDeck_of_coarse (lineFinerCoarse_of_companion lineRowCompanion_proved)) landingAct
    (ordinaryZeroResponseCur_of_readersLt
      (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
    (emptyZeroResponseCur_of_core (emptyZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (ordinaryActiveExitCur_of_pairs (ordinaryActivePairs_of_firstResponse hOF)
      (terminalSigned_of_inputs hS hM) hO (emptyActivePairs_of_firstResponse hEF)
      (emptyAmplifiedCur_of empty_twoCopy_pair_cur)
      (ordinaryZeroResponseCur_of_readersLt
        (ordinaryZeroReadersCoreLtCur_of (landingShapesCur_of_HK hH)))
      (landingShapesCur_of_HK hH) (selfInner_of_two hPS selfInnerReader_proved))
    (selfInner_of_two hPS selfInnerReader_proved)
    (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader mixedEmptyReader_proved))
    (mixedZeroResponseCur_of_core (mixedZeroReadersCoreCur_of (landingShapesCur_of_HK hH)))
    (mixedActiveExit_of_firstResponseA hMFA hMCA)

end SkewRibbonRecognition
