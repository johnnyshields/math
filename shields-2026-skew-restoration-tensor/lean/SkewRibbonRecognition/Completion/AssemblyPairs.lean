-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblyPairs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblyPairs.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblyPairs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdinaryActive
import SkewRibbonRecognition.Completion.MixedActive
import SkewRibbonRecognition.Completion.LandingMates

/-!
# The recognition assembly through the active pairs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`, with both active exits
reduced to their active pairs (`ordinaryActiveExit_of_pairs`, `mixedActiveExit_of_pairs`) and the
three zero responses to their readers without the mates (`mates_of_ctx`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`thm:recognition`**, at `act = landingAct`, with the ordinary active exit reduced to
`ph:active-dichotomy` and the inputs `ge:terminal-signed`, `ge:ordinary-amplified`; the mixed
active exit to `ge:high-head`, `ge:zero-second-response` and the inputs `ph:vanishing`,
`ph:two-copy-equation`; the three zero responses to their readers; `rt:line-finer` to the coarse
statement of its deck branch; and `rt:mixed-empty` to its cofactor reading. -/
theorem recognition_of_pairs (hp : PeriodRigidity) (hLC : LineFinerCoarse)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOP : OrdinaryActivePairs) (hT : TerminalSigned) (hO : OrdinaryAmplified)
    (hEP : EmptyActivePairs) (hEA : EmptyAmplified) (hSC : SelfInnerCoarse)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMP : MixedActivePairs)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_readers_mixed hp hLC (ordinaryZeroReaders_of_core hOR)
    (emptyZeroReaders_of_core hER)
    (ordinaryActiveExit_of_pairs hOP hT hO hEP hEA
      (ordinaryZeroResponse_of_readers (ordinaryZeroReaders_of_core hOR)) (selfInner_of_coarse hSC))
    hSC hMER (mixedZeroReaders_of_core hMR) (mixedActiveExit_of_pairs hMP hMC)

end SkewRibbonRecognition
