-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplEndpointSkewZero.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplEndpointSkewZero.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplEndpointSkewZero.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplTailReduce
import SkewRibbonRecognition.Endpoints.EndpointScalarWrapper

/-!
# `EndpointTailIdentity` from the skew-sum zero equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`.  The skew sum of the
first responses gives, at the contacts `(v, 0)`, the zero equation
\([z^{K}]\{P'(C_J - 1) - (G_J - 1)P^{*'}\} = 0\) with \(K = N + \delta\), \(P' = [H G_J]_{<N}\),
\(P^{*'} = [H C_J]_{<N}\).

* `EndpointSkewZero`: that equation at every landing of `EndpointHyp`, over the coframes of
  `Λ`.  It is the exact output required of the fine-to-Λ transfer.
* `endpointTailIdentity_of_skewZero`: `EndpointTailIdentity` from `EndpointSkewZero`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Polynomial

/-- **The skew-sum zero equation** at every landing of `EndpointHyp`. -/
def EndpointSkewZero : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    EndpointHyp L →
    PowerSeries.coeff (SkewGluing.span L.μ.E + L.δ.toNat)
      ((((PowerSeries.trunc (SkewGluing.span L.μ.E)
          (seriesOf Endpoints.fracLetters *
            ((coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) :
              (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) :
            (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) *
          (((leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) :
            (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda)) - 1)
        - (((coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) :
            (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda)) - 1) *
          (((PowerSeries.trunc (SkewGluing.span L.μ.E)
          (seriesOf Endpoints.fracLetters *
            ((leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) :
              (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) :
            (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda)))) = 0

/-- **`EndpointTailIdentity` from the skew-sum zero equation.** -/
theorem endpointTailIdentity_of_skewZero (h : EndpointSkewZero) : EndpointTailIdentity :=
  fun n F H χ ψ L hb hy =>
    tail_of_skew_zero _ _ _ _ _ (h n F H χ ψ L hb hy)

end SkewRibbonRecognition
