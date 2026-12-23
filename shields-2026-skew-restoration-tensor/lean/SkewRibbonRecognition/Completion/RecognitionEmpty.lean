-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/RecognitionEmpty.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/RecognitionEmpty.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/RecognitionEmpty.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SelfEmptyFinal
import SkewRibbonRecognition.Completion.RecognitionNF

/-!
# The recognition assembly with the empty reader proved

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition` and `rt:self-inner`.  The
reader hypothesis `SelfInnerReader` of the earlier assembly splits into the empty finer, proved by
`selfInnerReader_empty`, and the positive case-(a) finer at `v < w`, which remains a hypothesis
(`SelfInnerReaderPositive`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`rt:self-inner`, the reader case at a positive case-(a) finer with `v < w`.** -/
def SelfInnerReaderPositive : Prop :=
  ∀ L : LandingData, Reflection L → L.μ.W.Nonempty → L.μ.case = .a → L.μ.width < L.w →
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q → ¬ SelfInnerNoReader L →
      EndpointProductEq L.V L.V'

/-- The reader case of `rt:self-inner` from its positive half; the empty half is proved. -/
theorem selfInnerReader_of_positive (hP : SelfInnerReaderPositive) : SelfInnerReader := by
  intro L hRef hcase hG hNR
  by_cases hW : L.μ.W = ∅
  · exact selfInnerReader_empty L hRef hW hG hNR
  · rcases hcase with h | ⟨hc, hv⟩
    · exact absurd h hW
    · exact hP L hRef (Finset.nonempty_iff_ne_empty.mpr hW) hc hv hG hNR

/-- `rt:self-inner` from `rt:principal-star` and the positive reader. -/
theorem selfInner_of_pos (hPS : PrincipalStar) (hP : SelfInnerReaderPositive) : SelfInner :=
  selfInner_of_two hPS (selfInnerReader_of_positive hP)

/-- **`thm:recognition`** with the empty reader proved: the hypotheses are those of
`recognition_of_remaining_nf` with `SelfInnerReader` replaced by `SelfInnerReaderPositive`. -/
theorem recognition_of_remaining_pos
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hPS : PrincipalStar) (hP : SelfInnerReaderPositive)
    (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) :
    Recognition :=
  recognition_of_remaining_nf hOR hER hOF hS hM hO hEF hEA hPS (selfInnerReader_of_positive hP)
    hMR hMF hMC

end SkewRibbonRecognition
