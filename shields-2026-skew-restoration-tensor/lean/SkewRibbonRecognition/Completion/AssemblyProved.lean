-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblyProved.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblyProved.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblyProved.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblyCompanion
import SkewRibbonRecognition.Completion.ZeroReaderProofs
import SkewRibbonRecognition.Completion.PeriodRigidityProof
import SkewRibbonRecognition.Completion.LineRowProofsSchur
import SkewRibbonRecognition.Completion.LineFinerGcd
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastFinal
import SkewRibbonRecognition.BoundaryApp.WideEmpty
import SkewRibbonRecognition.BoundaryApp.WideOrdinary
import SkewRibbonRecognition.BoundaryApp.LineFiner

/-!
# The recognition assembly and the preprocessing with the proved inputs wired

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:preprocessing` and `thm:recognition`.

`lineRowCompanion_proved` discharges the row companion of the gcd-one line finer, so the line-finer
lemma `RtLineFiner` is proved (`rtLineFiner_proved`) and `preprocessing_proved` is `rt:preprocessing`
with no hypothesis.  `recognition_of_remaining` is `thm:recognition` with `PeriodRigidity`,
`LineRowCompanion` and `MixedEmptyReader` supplied by `periodRigidity`, `lineRowCompanion_proved`
and `mixedEmptyReader_proved`; the fourteen hypotheses it still takes are the readers of the zero
first matrix at ordinary, empty and mixed finers, the first-response identities at ordinary, empty
and mixed finers, the endpoint splice scalar and the mixed upper endpoint clause, the ordinary and
empty amplified lemmas, the three self-rotational inputs, and the private children of a mixed
active pair.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **`rt:line-finer`**, with its row companion proved. -/
theorem rtLineFiner_proved : RtLineFiner :=
  rtLineFiner_of_branches lineFinerGcd (lineFinerDeck_of_companion lineRowCompanion_proved)

/-- **`rt:preprocessing`.**  Under the hypotheses of `thm:recognition` and equal periods, either
the prescribed-fiber conclusion holds, or the landing of `rt:lower-landing` is a `LandingData` with
the narrow-domain data; the wide, boundary and line-finer inputs are all proved. -/
theorem preprocessing_proved {n : ℕ} {F H : Diagram} {χ ψ : Chart} (h : OriginalCharts n F H χ ψ)
    (hp : χ.period = ψ.period) :
    MainFiber H χ ∨ ∃ (L : Comparison.LandingData) (t t' : ℤ × ℤ) (η₂ : MarkedInner),
      (η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) ∧ χ.ω.E = translate t L.E ∧ η₂.E = translate t' L.U ∧
      L.w = χ.ω.width ∧ ¬ LineInner L.μ :=
  preprocessing h hp rtWide rtBoundary rtLineFiner_proved

/-- **`rt:preprocessing`, with the transferred upper mark**, with every input proved. -/
theorem preprocessing_transfer_proved {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    (h : OriginalCharts n F H χ ψ) (hp : χ.period = ψ.period) :
    MainFiber H χ ∨ ∃ (L : Comparison.LandingData) (t t' : ℤ × ℤ) (η₂ : MarkedInner),
      (η₂ = ψ.ω ∨ η₂ = ψ.ω.rotate) ∧ χ.ω.E = translate t L.E ∧ η₂.E = translate t' L.U ∧
      L.w = χ.ω.width ∧ ¬ LineInner L.μ ∧
      (χ.ω.translate (-(sw L.E) - t)).E = SkewGluing.normalize L.E ∧
      (MarkedInner.mk (SkewGluing.normalize L.U) (χ.ω.translate (-(sw L.E) - t)).W χ.ω.v
        χ.ω.case).IsLegal :=
  preprocessing_transfer h hp rtWide rtBoundary rtLineFiner_proved

/-- **`thm:recognition`**, with the period rigidity, the row companion of the line finer and the
mixed empty reader proved. -/
theorem recognition_of_remaining
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hSA : SelfInnerActivation) (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) :
    Recognition :=
  recognition_of_companion periodRigidity lineRowCompanion_proved hOR hER hOF hS hM hO hEF hEA hSA
    hPS hSR mixedEmptyReader_proved hMR hMF hMC

/-- **`thm:recognition`**, with the three zero readers read from the response identities at the
landing (`LandingFirstResponseIdentities`) in place of the three reader Props. -/
theorem recognition_of_identities (hI : LandingFirstResponseIdentities)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hSA : SelfInnerActivation) (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMF : MixedFirstResponse) (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_remaining (ordinaryZeroReadersCore_of hI) (emptyZeroReadersCore_of hI) hOF hS hM
    hO hEF hEA hSA hPS hSR (mixedZeroReadersCore_of hI) hMF hMC

end SkewRibbonRecognition
