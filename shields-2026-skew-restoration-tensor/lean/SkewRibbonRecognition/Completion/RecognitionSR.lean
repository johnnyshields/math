-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/RecognitionSR.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/RecognitionSR.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/RecognitionSR.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.RecognitionCurFinal
import SkewRibbonRecognition.Completion.RecognitionEmpty
import SkewRibbonRecognition.Completion.PosReaderFinal
import SkewRibbonRecognition.Completion.PosRecordFinal

/-!
# `thm:recognition` without the self-inner reader input

The reader case of `rt:self-inner` is proved: the empty half by `selfInnerReader_empty` and the
positive half by `selfInnerReaderPositive_of_recordIdentity posRecordIdentity`, so the binder
`hSR : SelfInnerReader` of `recognition_combined_curA` is discharged
(`selfInnerReader_proved`, `recognition_combined_curSR`).

Sorry-free.
-/

namespace SkewRibbonRecognition

/-- The reader case of `rt:self-inner`. -/
theorem selfInnerReader_proved : SelfInnerReader :=
  selfInnerReader_of_positive (selfInnerReaderPositive_of_recordIdentity posRecordIdentity)

/-- **`thm:recognition`** with `hSR` removed from `recognition_combined_curA`. -/
theorem recognition_combined_curSR (hH : LandingHNonzeroInput)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_combined_curA hH hOF hS hM hO hEF hEA hPS selfInnerReader_proved hMFA hMCA

end SkewRibbonRecognition
