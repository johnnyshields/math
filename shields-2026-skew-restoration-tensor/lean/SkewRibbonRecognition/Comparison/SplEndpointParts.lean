-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplEndpointParts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplEndpointParts.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplEndpointParts.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplEndpointSkewZero
import SkewRibbonRecognition.Comparison.SplSkewZeroAlg
import SkewRibbonRecognition.Comparison.SplLeftCoframeConv

/-!
# `EndpointSkewZero` from the four coefficient identities

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: `EndpointParts` is
the conjunction of the skew sum `S`, the low rows `L1`, the border `Lv` and the low columns `L2`
(`skewZero_of_parts`) for the coframes of `J` over the letters of `Λ`, at the contacts `(v, 0)`
and `δ = v - w`; `endpointSkewZero_of_parts` derives `EndpointSkewZero` from it.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Polynomial

/-- The skew sum over the outside interval. -/
def EndpointS (L : LandingData) : Prop :=
  ∑ m ∈ Finset.Ico (L.δ.toNat + 1) (SkewGluing.span L.μ.E + L.δ.toNat - L.μ.width),
        PowerSeries.coeff m (seriesOf Endpoints.fracLetters *
          ((leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) :
            (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) *
          (coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2)).coeff
            (SkewGluing.span L.μ.E + L.δ.toNat - m)
      = ∑ i ∈ Finset.Ico (L.μ.width + 1) (SkewGluing.span L.μ.E),
          PowerSeries.coeff i (seriesOf Endpoints.fracLetters *
            ((coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) :
              (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) *
          (leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2)).coeff
            (SkewGluing.span L.μ.E + L.δ.toNat - i)
        + (coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2)).coeff
            (SkewGluing.span L.μ.E + L.δ.toNat - L.μ.width) *
          PowerSeries.coeff L.μ.width (seriesOf Endpoints.fracLetters *
            ((coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) :
              (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda)))

/-- The vanishing of the low rows. -/
def EndpointL1 (L : LandingData) : Prop :=
  ∑ i ∈ Finset.range L.μ.width,
        PowerSeries.coeff i (seriesOf Endpoints.fracLetters *
          ((coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) :
            (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) *
        (leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2)).coeff
          (SkewGluing.span L.μ.E + L.δ.toNat - i) = 0

/-- The border identity `C_{K-v} = G_{K-v}`. -/
def EndpointLv (L : LandingData) : Prop :=
  (leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2)).coeff
        (SkewGluing.span L.μ.E + L.δ.toNat - L.μ.width)
      = (coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2)).coeff
        (SkewGluing.span L.μ.E + L.δ.toNat - L.μ.width)

/-- The vanishing of the low columns. -/
def EndpointL2 (L : LandingData) : Prop :=
  ∑ m ∈ Finset.Ico (SkewGluing.span L.μ.E + L.δ.toNat - L.μ.width) (SkewGluing.span L.μ.E),
        PowerSeries.coeff m (seriesOf Endpoints.fracLetters *
          ((leftCoframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2) :
            (FractionRing Lambda)[X]) : PowerSeries (FractionRing Lambda))) *
        (coframeOf Endpoints.fracLetters (betaDiagramOf (cellProfile L.μ.E).2)).coeff
          (SkewGluing.span L.μ.E + L.δ.toNat - m) = 0

/-- **The four coefficient identities** at the landing `L`, for the coframes of `J` over the
letters of `Λ`, with `N` the span of `J`, `v` the width and `δ = v - w`. -/
structure EndpointParts (L : LandingData) : Prop where
  S : EndpointS L
  L1 : EndpointL1 L
  Lv : EndpointLv L
  L2 : EndpointL2 L

/-- **The right coframe has degree below the span.** -/
theorem coframeOf_coeff_eq_zero {n : ℕ} (P : Profile n) (j : ℕ) (hj : P.xi 0 ≤ j) :
    (coframeOf fracLetters (betaDiagramOf P)).coeff j = 0 := by
  rw [coeff_coframeOf_eq_gfullK]
  unfold gfullK
  have hj0 : (j : ℤ) ≠ 0 := by
    have := P.zeta_nonneg (Fin.last n)
    have h2 := Endpoints.zeta_lt_xi_zero P (Fin.last n)
    rw [Profile.zeta_last] at h2
    omega
  rw [if_neg hj0, dif_neg]
  rintro ⟨i, hi⟩
  have := Endpoints.zeta_lt_xi_zero P i.castSucc
  omega

/-- **`EndpointSkewZero` from the four coefficient identities.** -/
theorem endpointSkewZero_of_parts
    (h : ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
      EndpointHyp L → EndpointParts L) : EndpointSkewZero := by
  intro n F H χ ψ L hb hy
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hN : (SkewGluing.span L.μ.E : ℤ) = L.μ.period + L.μ.width := hsp
  have hw := hy.w_lt
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hspan : (cellProfile L.μ.E).2.xi 0 = (SkewGluing.span L.μ.E : ℤ) :=
    (span_eq_xi_zero L.legal.1.1).symm
  have hP := h n F H χ ψ L hb hy
  refine skewZero_of_parts _ _ _ _ L.μ.width L.δ.toNat (by omega) (by omega) ?_ hP.S hP.L1 hP.Lv
    hP.L2
  intro j hj
  exact coframeOf_coeff_eq_zero (cellProfile L.μ.E).2 j (by omega)

end SkewRibbonRecognition
