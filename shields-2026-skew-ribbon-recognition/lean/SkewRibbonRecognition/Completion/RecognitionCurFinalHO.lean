/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Completion.ToepRecognitionCurE
import SkewRibbonRecognition.Children.TwoCopyPairProof

/-!
# `thm:recognition` with the ordinary two-copy `G`-equation proved

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition` (`ph:ordinary-two-copy`):
`recognition_combined_curE` with `OrdinaryAmplifiedCur` supplied by `ordinaryTwoCopyPairCur_of`
from the mark-cofactor hypothesis `Ψ`.

* `recognition_combined_curF`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewRibbonRecognition.Comparison

theorem recognition_combined_curF
    (hΨ : OrdinaryMarkCofactorEq) (hH : LandingHNonzeroInputK)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hEF : EmptyFirstResponse) (hPS : PrincipalStar)
    (hMFA : MixedFirstResponseA) (hMCA : MixedPrivateChildrenA) : Recognition :=
  recognition_combined_curE hH hOF hS hM (ordinaryAmplifiedCur_of (ordinaryTwoCopyPairCur_of hΨ))
    hEF hPS hMFA hMCA

end SkewRibbonRecognition
