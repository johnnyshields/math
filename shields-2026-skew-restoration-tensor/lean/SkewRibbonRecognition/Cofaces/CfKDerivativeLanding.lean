-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CfKDerivativeLanding.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CfKDerivativeLanding.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CfKDerivativeLanding.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.CfKDerivative
import SkewRibbonRecognition.Cofaces.LandingAlphabetDerivative

/-!
# The derivative of the ordinary first-order response along an outside denominator coordinate

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:first-response`, `ph:ordinary-pair`): the derivative
of `F_{1,P_p} = -cf_{p-δ} / cf_{r+s}` along the coordinate `G_g` of an outside denominator, as an
explicit expression in the wave-free alphabet and the derivative of its letters.

* `landingF₁_inl_ordinary_derivative`: `D F_{1,P_p}` at a private row.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **The derivative of the ordinary first-order response.**  Outside the mixed case, along the
outside denominator coordinate `g`, at a private row `v < p - δ < r`:
`D F_{1,P_p}` is `cf_{r+s}⁻² (-D cf_{p-δ} · cf_{r+s} + cf_{p-δ} · D cf_{r+s})` when `p - δ` is
a native row of `J`, and `0` otherwise, where `D cf` is the explicit `T⁻¹` expression
`cfKDer` for the letters `h = landingBaseAlphabet L s t`, whose derivative is
`landingBaseAlphabet_der_G`.  The hypothesis `hdet` is `base_rotate_det_ne_zero`. -/
theorem landingF₁_inl_ordinary_derivative (hmix : ¬ L.μ.case.IsMixed)
    (g : OutsideG L.μ.E L.μ.width) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hdet : (jtK (landingBaseAlphabet L s.toNat t.toNat)
      (properRows (cellProfile L.μ.E).2.rotate) (properCols (cellProfile L.μ.E).2.rotate)).det
        ≠ 0) :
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
      else 0 := by
  classical
  let _ : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  rw [landingF₁_inl_ordinary hc hW hph σ p hb1 hb2]
  split_ifs with hx
  · exact cfK_ratio_derivative _ _ _ hdet _ _
  · simp

end SkewRibbonRecognition
