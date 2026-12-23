-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblyFirstResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblyFirstResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblyFirstResponse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblyPairs
import SkewRibbonRecognition.Cofaces.ActiveProducers

/-!
# The recognition assembly through the first-response identities

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`, with the three active
pairs produced from the first-response identities of `ph:first-response`, `ph:ordinary-pair` and
`ph:CF0` (`ordinaryActivePairs_of_firstResponse`, `emptyActivePairs_of_firstResponse`,
`mixedActivePairs_of_firstResponse`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`thm:recognition`**, as `recognition_of_pairs` with the active pairs read off the
first-response identities. -/
theorem recognition_of_firstResponse (hp : PeriodRigidity) (hLC : LineFinerCoarse)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hT : TerminalSigned) (hO : OrdinaryAmplified)
    (hEF : EmptyFirstResponse) (hEA : EmptyAmplified) (hSC : SelfInnerCoarse)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_pairs hp hLC hOR hER (ordinaryActivePairs_of_firstResponse hOF) hT hO
    (emptyActivePairs_of_firstResponse hEF) hEA hSC hMER hMR
    (mixedActivePairs_of_firstResponse hMF) hMC

end SkewRibbonRecognition
