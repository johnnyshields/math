-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblySplit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblySplit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblySplit.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblyFirstResponse
import SkewRibbonRecognition.Completion.SelfInnerSplit
import SkewRibbonRecognition.Completion.LineTail

/-!
# The recognition assembly through the tail product and the self-inner split

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`, as
`recognition_of_firstResponse` with `rt:line-finer` reduced to its tail product
(`lineFinerCoarse_of_tail`, boundary reconstruction proved), and, in `recognition_of_split`, also
`rt:self-inner` reduced to `ph:activation` on the self-rotational finer, `rt:principal-star`, the
reader case and `rt:endpoint-product` (`selfInnerCoarse_of_split`, the no-reader case and the
vertical finer proved).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`thm:recognition`**, as `recognition_of_firstResponse` with `rt:line-finer` reduced to the
tail product `rt:tail-product`. -/
theorem recognition_of_tail (hp : PeriodRigidity) (hLT : LineFinerTail)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hT : TerminalSigned) (hO : OrdinaryAmplified)
    (hEF : EmptyFirstResponse) (hEA : EmptyAmplified) (hSC : SelfInnerCoarse)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_firstResponse hp (lineFinerCoarse_of_tail hLT) hOR hER hOF hT hO hEF hEA hSC
    hMER hMR hMF hMC

/-- **`thm:recognition`**, as `recognition_of_tail` with `rt:self-inner` reduced to its four
paper inputs. -/
theorem recognition_of_split (hp : PeriodRigidity) (hLT : LineFinerTail)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hT : TerminalSigned) (hO : OrdinaryAmplified)
    (hEF : EmptyFirstResponse) (hEA : EmptyAmplified) (hSA : SelfInnerActivation)
    (hPS : PrincipalStar) (hSR : SelfInnerReader) (hEP : EndpointProductRecovery)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_tail hp hLT hOR hER hOF hT hO hEF hEA (selfInnerCoarse_of_split hSA hPS hSR hEP)
    hMER hMR hMF hMC

end SkewRibbonRecognition
