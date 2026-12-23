-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/SpliceScalar.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/SpliceScalar.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/SpliceScalar.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Endpoints.SpliceDeterminant

/-!
# The cross-multiplied endpoint scalar

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

With `S = D ◁ J` and `T = J ◁ B`, the splice determinant gives
`s_S = κ_D κ_J [z^{N+δ}] H C_D G_J` and `s_T = κ_J κ_B [z^{N+δ}] H C_J G_B`.  The whole scalar
identity `[z^{N+δ}] H (G_J C_D - C_J G_B) = 0`, in which `C_D` and `G_B` are the truncations of the
coframes of `W`, turns these into `κ_B s_S = κ_D s_T`.  The scalar identity is the input.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewCofactorIndependence SkewCoframeRigidity SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap Polynomial
open scoped Matrix

variable {L : Type*} [Field L] {j d c : ℕ}

/-- **`κ_B s_S = κ_D s_T`** from the whole scalar identity.  `hrow` says the two caps have the same
span, so both splices read the same coefficient. -/
theorem cross_mul_splices (h : ℕ → L) (J : BetaDiagram (j + 1)) (D : BetaDiagram (d + 1))
    (B : BetaDiagram (c + 1)) (hJ : IsNorm J) (hD : IsNorm D) (hB : IsNorm B)
    (hJu : IsUnit (properMatrixOf h J).det) (hDu : IsUnit (properMatrixOf h D).det)
    (hBu : IsUnit (properMatrixOf h B).det) (hrow : B.row 0 = D.row 0)
    (hscalar : PowerSeries.coeff (J.row 0 + D.row 0).toNat (seriesOf h *
      ((coframeOf h J * leftCoframeOf h D - leftCoframeOf h J * coframeOf h B : L[X]) :
        PowerSeries L)) = 0) :
    cornerOf h B * schurOf h (splice D J hD hJ) = cornerOf h D * schurOf h (splice J B hJ hB) := by
  rw [schurOf_splice_coframes h D J hD hJ hDu hJu, schurOf_splice_coframes h J B hJ hB hJu hBu]
  rw [hrow]
  have e : seriesOf h * ((coframeOf h J * leftCoframeOf h D - leftCoframeOf h J * coframeOf h B :
      L[X]) : PowerSeries L) =
      seriesOf h * ((leftCoframeOf h D * coframeOf h J : L[X]) : PowerSeries L) -
      seriesOf h * ((leftCoframeOf h J * coframeOf h B : L[X]) : PowerSeries L) := by
    rw [Polynomial.coe_sub, mul_sub, mul_comm (coframeOf h J)]
  rw [e, map_sub, sub_eq_zero] at hscalar
  rw [hscalar]
  ring_nf

end SkewRibbonRecognition.Endpoints
