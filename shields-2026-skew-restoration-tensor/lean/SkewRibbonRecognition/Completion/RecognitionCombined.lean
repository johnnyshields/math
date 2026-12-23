-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/RecognitionCombined.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/RecognitionCombined.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/RecognitionCombined.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.RecognitionNF
import SkewRibbonRecognition.Cofaces.EmptyLinkProved

/-!
# `thm:recognition` from the three finite-block shapes and nine further inputs

Combines the reductions proved so far: the ordinary and empty links, the readers below `r`
(`ordinaryLinkLt_proved`, `emptyLink_proved`), the mixed column link, the mates at targets at least
`r`, and `rt:self-inner` from `rt:principal-star` and its reader case (`selfInner_of_two`).

* `recognition_of_pairs_siLt`, `recognition_combined`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- The pairs-level assembly with `SelfInner` and the ordinary readers below `r`. -/
theorem recognition_of_pairs_siLt (hp : PeriodRigidity) (hLC : LineFinerCoarse)
    (hOR : OrdinaryZeroReadersCoreLt) (hER : EmptyZeroReadersCore)
    (hOP : OrdinaryActivePairs) (hT : TerminalSigned) (hO : OrdinaryAmplified)
    (hEP : EmptyActivePairs) (hEA : EmptyAmplified) (hSI : SelfInner)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMP : MixedActivePairs)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_inputs_line hp lineFinerGcd (lineFinerDeck_of_coarse hLC) landingAct
    (ordinaryZeroResponse_of_readersLt hOR)
    (emptyZeroResponse_of_readers (emptyZeroReaders_of_core hER))
    (ordinaryActiveExit_of_pairs hOP hT hO hEP hEA (ordinaryZeroResponse_of_readersLt hOR) hSI)
    hSI (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader hMER))
    (mixedZeroResponse_of_readers (mixedZeroReaders_of_core hMR))
    (mixedActiveExit_of_pairs hMP hMC)

/-- **`thm:recognition`** from the three finite-block shapes and ten further inputs. -/
theorem recognition_combined (hI : LandingFirstResponseIdentitiesLt'')
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_pairs_siLt periodRigidity (lineFinerCoarse_of_companion lineRowCompanion_proved)
    (ordinaryZeroReadersCoreLt_of hI.toLt'.toLt) (emptyZeroReadersCoreLt_of hI.toLt'.toLt)
    (ordinaryActivePairs_of_firstResponse hOF) (terminalSigned_of_inputs hS hM) hO
    (emptyActivePairs_of_firstResponse hEF) hEA (selfInner_of_two hPS hSR) mixedEmptyReader_proved
    (mixedZeroReadersCoreLt_of hI.toLt'.toLt) (mixedActivePairs_of_firstResponse hMF) hMC

end SkewRibbonRecognition
