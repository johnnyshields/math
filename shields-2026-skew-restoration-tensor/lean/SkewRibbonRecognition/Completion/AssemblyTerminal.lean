-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/AssemblyTerminal.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/AssemblyTerminal.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/AssemblyTerminal.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AssemblySplit
import SkewRibbonRecognition.Completion.AssemblyEndpoint
import SkewRibbonRecognition.Children.TerminalSignedExit
import SkewRibbonRecognition.Endpoints.PartA

/-!
# The recognition assembly through the signed terminal comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `thm:recognition`, as `recognition_of_tail`
with `ge:terminal-signed` reduced to the endpoint clause of `ph:mixed-upper-sign` (`MixedUpperEndpoint`) and
the whole endpoint scalar identity of `ph:endpoint-splice` (`EndpointSpliceScalar`); the endpoint
itself is `ge:endpoint-splice` (`endpoint_splice_proved`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial

/-- **`ph:endpoint-splice`, the whole scalar identity.**  At a landing satisfying the hypotheses of
`ph:endpoint-splice`, the coefficient of `z^{N + δ}` of `H (G_J [C_W]_{<δ} - C_J [G_W]_{<δ})`
vanishes. -/
def EndpointSpliceScalar : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    EndpointHyp L →
    PowerSeries.coeff ((span L.μ.E : ℤ) + L.δ).toNat (seriesOf Endpoints.fracLetters *
      ((coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          Endpoints.truncPoly (leftCoframeOf Endpoints.fracLetters
            (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat -
        leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          Endpoints.truncPoly (coframeOf Endpoints.fracLetters
            (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat :
        (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) = 0

/-- `ph:endpoint-splice` at every branch context, from its scalar identity. -/
theorem endpointSpliceStatement_of_scalar (hS : EndpointSpliceScalar) :
    ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → EndpointSpliceStatement L n := by
  intro n F H χ ψ L hc hy
  exact Endpoints.endpointSplice_statement L n hc.2.2.2.2.2 (hS n F H χ ψ L hc hy) hy

/-- **`TerminalSigned`** from its four inputs. -/
theorem terminalSigned_of_inputs (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint) : TerminalSigned :=
  terminalSigned_of (terminalEndpoint_of (endpointSpliceStatement_of_scalar hS) hM)

/-- **`thm:recognition`**, as `recognition_of_tail` with `ge:terminal-signed` reduced. -/
theorem recognition_of_terminal (hp : PeriodRigidity) (hLT : LineFinerTail)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint) (hO : OrdinaryAmplified)
    (hEF : EmptyFirstResponse) (hEA : EmptyAmplified) (hSC : SelfInnerCoarse)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_tail hp hLT hOR hER hOF (terminalSigned_of_inputs hS hM) hO hEF hEA hSC
    hMER hMR hMF hMC

/-- **`thm:recognition`**, as `recognition_of_endpoint` with `ge:terminal-signed` reduced to the
endpoint scalar identity and the endpoint clause of `ph:mixed-upper-sign`. -/
theorem recognition_of_endpointTerminal (hp : PeriodRigidity) (hLN : LineNegativeGroups)
    (hOR : OrdinaryZeroReadersCore) (hER : EmptyZeroReadersCore)
    (hOF : OrdinaryFirstResponse) (hS : EndpointSpliceScalar) (hM : MixedUpperEndpoint)
    (hO : OrdinaryAmplified) (hEF : EmptyFirstResponse) (hEA : EmptyAmplified)
    (hSA : SelfInnerActivation) (hPS : PrincipalStar) (hSR : SelfInnerReader)
    (hMER : MixedEmptyReader) (hMR : MixedZeroReadersCore) (hMF : MixedFirstResponse)
    (hMC : MixedPrivateChildren) : Recognition :=
  recognition_of_endpoint hp hLN hOR hER hOF (terminalSigned_of_inputs hS hM) hO hEF hEA hSA hPS
    hSR hMER hMR hMF hMC

end SkewRibbonRecognition
