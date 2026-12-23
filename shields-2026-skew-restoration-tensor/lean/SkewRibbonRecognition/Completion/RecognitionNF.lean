-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/RecognitionNF.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/RecognitionNF.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/RecognitionNF.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblyProved
import SkewRibbonRecognition.Completion.ReflectionWindows

/-!
# The recognition assembly with `rt:self-inner` proved from `rt:principal-star` and the reader

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition` and `rt:self-inner`.

`rt:self-inner` is `SelfInner`.  `selfInner_of_coarse_nf` proves it from its scalar calculation in
the branch where the prescribed fiber fails, and `selfInnerActivationBr_of_upper` with
`reflectionWindows` discharges the activation at the self-rotational finer: the half-turn of the
composite exchanges the end windows of `J`, so the narrow upper of such a landing is ordinary.
The consumers below take `SelfInner` where the earlier chain took `SelfInnerCoarse`; the
activation hypothesis `SelfInnerActivation` is gone and `PrincipalStar` and `SelfInnerReader` remain.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`rt:self-inner`** from `rt:principal-star` and the reader case of `rt:self-inner`. -/
theorem selfInner_of_two (hPS : PrincipalStar) (hSR : SelfInnerReader) : SelfInner :=
  selfInner_of_coarse_nf
    (selfInnerCoarse_of_split_nf (selfInnerActivationBr_of_upper (reflectionUpperOrdinary_of_windows reflectionWindows))
      hPS hSR endpointProductRecovery)

/-- The pairs-level recognition assembly with `SelfInner` in place of `SelfInnerCoarse`. -/
theorem recognition_of_pairs_si (hp : PeriodRigidity) (hLC : LineFinerCoarse)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOP : OrdinaryActivePairs) (hT : TerminalSigned) (hO : OrdinaryAmplified)
    (hEP : EmptyActivePairs) (hEA : EmptyAmplified) (hSI : SelfInner)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMP : MixedActivePairs)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_inputs_line hp lineFinerGcd (lineFinerDeck_of_coarse hLC) landingAct
    (ordinaryZeroResponse_of_readers (ordinaryZeroReaders_of_core hOR))
    (emptyZeroResponse_of_readers (emptyZeroReaders_of_core hER))
    (ordinaryActiveExit_of_pairs hOP hT hO hEP hEA
      (ordinaryZeroResponse_of_readers (ordinaryZeroReaders_of_core hOR)) hSI)
    hSI (mixedEmptyUpper_of_core (mixedEmptyCore_of_reader hMER))
    (mixedZeroResponse_of_readers (mixedZeroReaders_of_core hMR))
    (mixedActiveExit_of_pairs hMP hMC)

/-- The first-response recognition assembly with `SelfInner` in place of `SelfInnerCoarse`. -/
theorem recognition_of_firstResponse_si (hp : PeriodRigidity) (hLC : LineFinerCoarse)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hT : TerminalSigned) (hO : OrdinaryAmplified)
    (hEF : EmptyFirstResponse) (hEA : EmptyAmplified) (hSI : SelfInner)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_pairs_si hp hLC hOR hER (ordinaryActivePairs_of_firstResponse hOF) hT hO
    (emptyActivePairs_of_firstResponse hEF) hEA hSI hMER hMR
    (mixedActivePairs_of_firstResponse hMF) hMC

/-- **`thm:recognition`** with `rt:self-inner` as a hypothesis. -/
theorem recognition_of_remaining_si
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hSI : SelfInner) (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_firstResponse_si periodRigidity (lineFinerCoarse_of_companion lineRowCompanion_proved)
    hOR hER hOF (terminalSigned_of_inputs hS hM) hO hEF hEA hSI mixedEmptyReader_proved hMR hMF hMC

/-- **`thm:recognition`**, with `rt:self-inner` proved from `rt:principal-star` and the reader case:
the hypotheses `SelfInnerActivation` and `SelfInnerCoarse` of the earlier assembly are gone. -/
theorem recognition_of_remaining_nf
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) :
    Recognition :=
  recognition_of_remaining_si hOR hER hOF hS hM hO hEF hEA (selfInner_of_two hPS hSR) hMR hMF hMC

end SkewRibbonRecognition
