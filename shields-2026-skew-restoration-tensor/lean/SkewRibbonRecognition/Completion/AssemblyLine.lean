-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblyLine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblyLine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblyLine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblySplit
import SkewRibbonRecognition.Completion.LineDecks

/-!
# The recognition assembly through the negative groups of a line finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`, as `recognition_of_tail`
with `rt:line-finer` reduced to its negative groups (`rt:line-negative-deck`,
`LineNegativeGroups`); the grouped decks, Dodgson's identity `rt:tail-product` and boundary
reconstruction are proved.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`thm:recognition`**, with `rt:line-finer` reduced to `LineNegativeGroups`. -/
theorem recognition_of_lineNegative (hp : PeriodRigidity) (hLN : LineNegativeGroups)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hT : TerminalSigned) (hO : OrdinaryAmplified)
    (hEF : EmptyFirstResponse) (hEA : EmptyAmplified) (hSC : SelfInnerCoarse)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_tail hp (lineFinerTail_of_decks (lineGroupedDecks_of_negative hLN)) hOR hER hOF
    hT hO hEF hEA hSC hMER hMR hMF hMC

end SkewRibbonRecognition
