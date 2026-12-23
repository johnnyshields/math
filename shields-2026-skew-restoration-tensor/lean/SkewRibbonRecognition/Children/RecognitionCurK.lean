-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/RecognitionCurK.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/RecognitionCurK.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/RecognitionCurK.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.RecognitionCurJ
import SkewRibbonRecognition.Children.OrdinaryClockFreeProof

/-!
# `thm:recognition` with the ordinary first response from two named statements

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`: `recognition_combined_curJ`
with `OrdinaryClockFree` proved, so that `OrdinaryFirstResponse` is replaced by
`OrdinaryActiveWeight` and `OrdinaryTerminalPair` alone.

* `ordinaryFirstResponseCur_of_two`, `recognition_combined_curK`.

Sorry-free.
-/

namespace SkewRibbonRecognition

theorem ordinaryFirstResponseCur_of_two (hΨ : OrdinaryMarkCofactorEq)
    (hW : OrdinaryActiveWeight) (hT : OrdinaryTerminalPair) : OrdinaryFirstResponseCur :=
  ordinaryFirstResponseCur_of_three hΨ hW ordinaryClockFree_proved hT

theorem recognition_combined_curK (hΨ : OrdinaryMarkCofactorEq)
    (hAW : OrdinaryActiveWeight) (hTP : OrdinaryTerminalPair)
    (hH : LandingHNonzeroInputK) (hS : EndpointSpliceScalar)
    (hM : MixedUpperEndpoint) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_combined_curJ hΨ hAW ordinaryClockFree_proved hTP hH hS hM hPS hMFA hMCA

end SkewRibbonRecognition
