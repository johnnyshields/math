-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblyCompanion.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblyCompanion.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblyCompanion.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineRow
import SkewRibbonRecognition.Completion.AssemblyTerminal

/-!
# The recognition assembly with the negative deck proved

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`, as
`recognition_of_endpointTerminal` with `rt:line-finer` reduced to its row companions
(`LineRowCompanion`): the negative deck `rt:line-negative-deck`, the independence of the
restored raw letters and the vertical finer are proved (`lineFinerCoarse_of_companion`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`thm:recognition`**, with `rt:line-finer` reduced to its row companions. -/
theorem recognition_of_companion (hp : PeriodRigidity) (hC : LineRowCompanion)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hSA : SelfInnerActivation) (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_firstResponse hp (lineFinerCoarse_of_companion hC) hOR hER hOF
    (terminalSigned_of_inputs hS hM) hO hEF hEA (selfInnerCoarse_of_three hSA hPS hSR) hMER hMR
    hMF hMC

end SkewRibbonRecognition
