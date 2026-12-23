-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/EndpointOffScalar.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/EndpointOffScalar.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/EndpointOffScalar.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplEndpointChain
import SkewRibbonRecognition.Comparison.SplEndpointParts

/-!
# The endpoint splice scalar off the main fiber

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`.  The statements of
`EndpointSkewZero`, `EndpointTailIdentity`, `EndpointLowEquation` and `EndpointSpliceScalar` range
over every branch context, including one whose prescribed fiber holds (`MainFiber H χ`), where the
inputs that produce them (`CurrentEq` through the matched upper pair) are not available.  The
copies here carry the premise `¬ MainFiber H χ`, the other branch of the `rt:preprocessing`
dichotomy, and the proofs are those of the originals with that premise passed through.

* `EndpointSpliceScalarOff`, `endpointSpliceScalarOff_of_inputs`, `endpointSpliceScalarOff_of_chain`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Polynomial

/-- off the main fiber -/
def EndpointSkewZeroOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L → ¬ MainFiber H χ →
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


/-- off the main fiber -/
def EndpointTailIdentityOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L → ¬ MainFiber H χ →
    EndpointHyp L →
    PowerSeries.coeff (SkewGluing.span L.μ.E + L.δ.toNat) (seriesOf Endpoints.fracLetters *
      ((coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          Endpoints.truncPoly (leftCoframeOf Endpoints.fracLetters
            (betaDiagramOf (cellProfile L.μ.E).2)) (L.δ.toNat + 1) -
        leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          Endpoints.truncPoly (coframeOf Endpoints.fracLetters
            (betaDiagramOf (cellProfile L.μ.E).2)) (L.δ.toNat + 1) :
        (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) = 0


/-- off the main fiber -/
def EndpointLowEquationOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L → ¬ MainFiber H χ →
    EndpointHyp L → 0 < L.w →
    markCofactor L.μ.W (L.w : ℤ) 0 = markCofactor L.μ.W L.μ.width L.δ

/-- `EndpointSpliceScalar` at the landings of a branch context off the main fiber. -/
def EndpointSpliceScalarOff : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    ¬ MainFiber H χ → EndpointHyp L →
    PowerSeries.coeff ((span L.μ.E : ℤ) + L.δ).toNat (seriesOf Endpoints.fracLetters *
      ((coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          Endpoints.truncPoly (leftCoframeOf Endpoints.fracLetters
            (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat -
        leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) *
          Endpoints.truncPoly (coframeOf Endpoints.fracLetters
            (betaDiagramOf (cellProfile L.μ.W).2)) L.δ.toNat :
        (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) = 0

theorem endpointSkewZeroOff_of_parts
    (h : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L → ¬ MainFiber H χ →
      EndpointHyp L → EndpointParts L) : EndpointSkewZeroOff := by
  intro n F H χ ψ L hb hmf hy
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hN : (SkewGluing.span L.μ.E : ℤ) = L.μ.period + L.μ.width := hsp
  have hw := hy.w_lt
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hspan : (cellProfile L.μ.E).2.xi 0 = (SkewGluing.span L.μ.E : ℤ) :=
    (span_eq_xi_zero L.legal.1.1).symm
  have hP := h n F H χ ψ L hb hmf hy
  refine skewZero_of_parts _ _ _ _ L.μ.width L.δ.toNat (by omega) (by omega) ?_ hP.S hP.L1 hP.Lv
    hP.L2
  intro j hj
  exact coframeOf_coeff_eq_zero (cellProfile L.μ.E).2 j (by omega)


theorem endpointTailIdentityOff_of_skewZeroOff (h : EndpointSkewZeroOff) : EndpointTailIdentityOff :=
  fun n F H χ ψ L hb hmf hy =>
    tail_of_skew_zero _ _ _ _ _ (h n F H χ ψ L hb hmf hy)


theorem endpointLowEquationOff_of_inputs
    (hI : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData),
      BranchCtx n F H χ ψ L → ¬ MainFiber H χ → EndpointHyp L → 0 < L.w → RowValueInputs L) :
    EndpointLowEquationOff := by
  intro n F H χ ψ L hb hmf hy hw
  have hca := endpoint_case_a L hy
  have hW := endpoint_nonempty L hy
  have hwv := hy.w_lt
  exact markCofactor_eq_of_rowValueZero hca hW hy.contacts
    (rowValueZero_of_inputs hca hW hy.contacts (hI n F H χ ψ L hb hmf hy hw) hw hwv)
    (by exact_mod_cast hw) (by exact_mod_cast hwv)

set_option maxHeartbeats 800000 in
/-- off the main fiber -/
theorem endpointSpliceScalarOff_of_inputs (h6 : EndpointTailIdentityOff) (hlow : EndpointLowEquationOff) :
    EndpointSpliceScalarOff := by
  intro n F H χ ψ L hc hmf hy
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
      have := hlow n F H χ ψ L hc hmf hy h0
      have e : (L.μ.width : ℤ) - (L.δ.toNat : ℤ) = L.w := by omega
      rw [e, hd]
      exact this
  have := endpoint_scalar_exact L.legal hca hy.contacts hW hdv hCG (h6 n F H χ ψ L hc hmf hy)
  have e : ((SkewGluing.span L.μ.E : ℤ) + L.δ).toNat = SkewGluing.span L.μ.E + L.δ.toNat := by
    omega
  rw [e]
  exact this


/-- `EndpointSpliceScalarOff` from the row-value inputs, the current equality and
`LandingHNonzero`, each off the main fiber. -/
theorem endpointSpliceScalarOff_of_chain
    (hI : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      ¬ MainFiber H χ → EndpointHyp L → 0 < L.w → RowValueInputs L)
    (hCE : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      ¬ MainFiber H χ → EndpointHyp L → CurrentEq L)
    (hH : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      ¬ MainFiber H χ → EndpointHyp L → LandingHNonzero L L.μ.width) : EndpointSpliceScalarOff :=
  endpointSpliceScalarOff_of_inputs
    (endpointTailIdentityOff_of_skewZeroOff
      (endpointSkewZeroOff_of_parts fun n F H χ ψ L hb hmf hy =>
        endpointParts_of_inputs (n := n) (F := F) (H := H) (χ := χ) (ψ := ψ) hy
          (hCE n F H χ ψ L hb hmf hy) (fun hw => hI n F H χ ψ L hb hmf hy hw)
          (hH n F H χ ψ L hb hmf hy)))
    (endpointLowEquationOff_of_inputs hI)

end SkewRibbonRecognition
