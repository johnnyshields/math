-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/EndpointScalarWrapper.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/EndpointScalarWrapper.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/EndpointScalarWrapper.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.EndpointScalarExact
import SkewRibbonRecognition.Endpoints.AreaBounds
import SkewRibbonRecognition.Completion.AssemblyTerminal

/-!
# `EndpointSpliceScalar` from the tail identity and the returned low equation

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-scalar`).

`EndpointSpliceScalar` quantifies over every branch context and every landing satisfying
`EndpointHyp`, and `EndpointHyp` pins the case completely: the finer is ordinary `(a)`, the
contacts are `(s, t) = (v, 0)`, and the width of the upper is `0 ≤ w < v`.  So there are no
uncovered cases (no empty, mixed or general-contact branch): `endpointSpliceScalar_of_inputs`
proves the whole predicate from two inputs.

* `EndpointTailIdentity`: the tail identity `[z^{N+δ}] H (G_J (C_J)_{≤δ} - C_J (G_J)_{≤δ}) = 0`
  at every such landing.
* `EndpointLowEquation`: `A_{w,0}(W) = A_{v,δ}(W)` at every such landing with `w > 0`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Polynomial

/-- **The tail identity** of `ph:endpoint-splice` at the contacts `(v, 0)`: the discarded-tail
expansion with `A = (G_J)_{≤δ}`, `A* = (C_J)_{≤δ}`. -/
def EndpointTailIdentity : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    EndpointHyp L →
    PowerSeries.coeff (SkewGluing.span L.μ.E + L.δ.toNat) (seriesOf Endpoints.fracLetters *
      ((coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          Endpoints.truncPoly (leftCoframeOf Endpoints.fracLetters
            (betaDiagramOf (cellProfile L.μ.E).2)) (L.δ.toNat + 1) -
        leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          Endpoints.truncPoly (coframeOf Endpoints.fracLetters
            (betaDiagramOf (cellProfile L.μ.E).2)) (L.δ.toNat + 1) :
        (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) = 0

/-- **The returned low equation** at every landing of `EndpointHyp` with `w > 0`. -/
def EndpointLowEquation : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    EndpointHyp L → 0 < L.w →
    markCofactor L.μ.W (L.w : ℤ) 0 = markCofactor L.μ.W L.μ.width L.δ

set_option maxHeartbeats 800000 in
/-- **`EndpointSpliceScalar` from the tail identity and the returned low equation.** -/
theorem endpointSpliceScalar_of_inputs (h6 : EndpointTailIdentity) (hlow : EndpointLowEquation) :
    EndpointSpliceScalar := by
  intro n F H χ ψ L hc hy
  have hca := endpoint_case_a L hy
  have hW := endpoint_nonempty L hy
  have hwv := hy.w_lt
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hd : ((L.δ.toNat : ℕ) : ℤ) = L.δ := Int.toNat_of_nonneg (by omega)
  have hdv : L.δ.toNat ≤ L.μ.width := by omega
  have hCG : (leftCoframe fracLetters (cellProfile L.μ.W).2).coeff L.δ.toNat =
      (rightCoframe fracLetters (cellProfile L.μ.W).2).coeff L.δ.toNat := by
    rcases Nat.eq_zero_or_pos L.w with h0 | h0
    · have : L.δ.toNat = L.μ.width := by omega
      rw [this]
      exact hCG_of_w_zero L.legal hca hy.contacts hW
    · refine hCG_of_cofactor_eq L.legal hca hy.contacts hW (by omega) ?_
      have := hlow n F H χ ψ L hc hy h0
      have e : (L.μ.width : ℤ) - (L.δ.toNat : ℤ) = L.w := by omega
      rw [e, hd]
      exact this
  have := endpoint_scalar_exact L.legal hca hy.contacts hW hdv hCG (h6 n F H χ ψ L hc hy)
  have e : ((SkewGluing.span L.μ.E : ℤ) + L.δ).toNat = SkewGluing.span L.μ.E + L.δ.toNat := by
    omega
  rw [e]
  exact this

end SkewRibbonRecognition
