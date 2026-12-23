-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblyEndpoint.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblyEndpoint.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblyEndpoint.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblyLine
import SkewRibbonRecognition.Completion.EndpointRecovery

/-!
# The recognition assembly with `rt:endpoint-product` proved

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`, as
`recognition_of_lineNegative` with `rt:self-inner` reduced to `ph:activation` on the
self-rotational finer, `rt:principal-star` and the reader case; `rt:endpoint-product` is
`endpointProductRecovery`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`rt:self-inner`** from `ph:activation`, `rt:principal-star` and the reader case. -/
theorem selfInnerCoarse_of_three (hSA : SelfInnerActivation) (hPS : PrincipalStar)
    (hSR : SelfInnerReader) : SelfInnerCoarse :=
  selfInnerCoarse_of_split hSA hPS hSR endpointProductRecovery

/-- **`thm:recognition`**, with `rt:line-finer` reduced to its negative groups and `rt:self-inner`
to three inputs. -/
theorem recognition_of_endpoint (hp : PeriodRigidity) (hLN : LineNegativeGroups)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hT : TerminalSigned) (hO : OrdinaryAmplified)
    (hEF : EmptyFirstResponse) (hEA : EmptyAmplified) (hSA : SelfInnerActivation)
    (hPS : PrincipalStar) (hSR : SelfInnerReader) (hMER : MixedEmptyReader)
    (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) :
    Recognition :=
  recognition_of_lineNegative hp hLN hOR hER hOF hT hO hEF hEA
    (selfInnerCoarse_of_three hSA hPS hSR) hMER hMR hMF hMC

end SkewRibbonRecognition
