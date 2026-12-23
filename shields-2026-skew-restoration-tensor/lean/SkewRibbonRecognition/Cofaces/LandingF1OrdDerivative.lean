-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LandingF1OrdDerivative.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LandingF1OrdDerivative.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LandingF1OrdDerivative.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CfKDerivativeLanding
import SkewRibbonRecognition.Cofaces.LandingFirstOrd

/-!
# The derivative of the ordinary first-order response, unconditionally

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:ordinary-pair`): the
rotated-determinant hypothesis of `landingF₁_inl_ordinary_derivative` is discharged by
`base_rotate_det_ne_zero`.

* `landingF₁_inl_ordinary_derivative'`: `D F_{1,P_p}` at a private row, no extra hypothesis.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

theorem landingF₁_inl_ordinary_derivative' (hmix : ¬ L.μ.case.IsMixed)
    (g : OutsideG L.μ.E L.μ.width) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period) :
    letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
    partialField (landingGC L g) (landingF₁ L s.toNat t.toNat σ (.inl p)) =
      if p.val - L.δ ∈ betaX L.μ.E then
        (cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2
            (L.μ.period + s))⁻¹ ^ 2 *
          (-(cfKDer (landingBaseAlphabet L s.toNat t.toNat) (partialField (landingGC L g))
              (cellProfile L.μ.E).2 (p.val - L.δ)) *
            cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (L.μ.period + s) +
            cfK (landingBaseAlphabet L s.toNat t.toNat) (cellProfile L.μ.E).2 (p.val - L.δ) *
              cfKDer (landingBaseAlphabet L s.toNat t.toNat) (partialField (landingGC L g))
                (cellProfile L.μ.E).2 (L.μ.period + s))
      else 0 :=
  landingF₁_inl_ordinary_derivative hc hW hph hmix g σ p hb1 hb2
    (base_rotate_det_ne_zero hc hW hph)

end SkewRibbonRecognition
