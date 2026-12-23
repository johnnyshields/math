-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1AgreeH.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1AgreeH.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryF1AgreeH.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryF1ValueH
import SkewRibbonRecognition.Cofaces.OrdFlagsH
import SkewRibbonRecognition.Cofaces.OrdRowsH

/-!
# Outside-constant ordinary values depend only on the non-outside coordinates

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-zero`): if the ordinary response at a
numerator input is independent of the outside coordinates, it is a quotient `pp / qq` of
polynomials in the non-outside coordinates, so the relation
`-cf_{p-δ}(point) · ev qq = ev pp · cf_{r+s}(point)` of `landingF₁_inl_ordinary_evalH` holds at every
good point with `pp`, `qq` involving no outside coordinate.

* `ordinaryValue_outside_freeH`.
* `ordinaryValue_eq_of_agreeH`: at two good points agreeing off the outside coordinates with
  `ev qq ≠ 0` the ratios `cf_{p-δ} / cf_{r+s}` agree.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {L : LandingData} (hc : L.μ.case = .a) {s t : ℤ}
  (hph : L.μ.HasPhases s t)
include hc hph

/-- **The ordinary value at a numerator input is outside-free.** -/
theorem ordinaryValue_outside_freeH (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (h : OutsideConstant L s.toNat t.toNat σ (.inl p)) :
    ∃ pp qq : CoordPoly L, qq ≠ 0 ∧
      (∀ j ∈ outsideCoordSet L, j ∉ pp.vars ∧ j ∉ qq.vars) ∧
      ∀ {K : Type*} [Field K] (ev : CoordPoly L →+* K),
        (chartBaseG L (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat).coeff 0 ≠ 0 →
        (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
          (properRows (cellProfile L.μ.E).2.rotate)
          (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 →
        -cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (p.val - L.δ) * ev qq =
          ev pp * cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (L.μ.period + s) := by
  obtain ⟨pp, qq, hq, hpq, hv⟩ := exists_reduced_of_partialField_eq_zero (outsideCoordSet L)
    (a := landingF₁ L s.toNat t.toNat σ (.inl p)) (by
      rintro k ⟨j, rfl⟩
      have := h j
      rcases j with p | g <;> simpa [outsideDer] using this)
  exact ⟨pp, qq, hq, hv, fun ev hG hD =>
    landingF₁_inl_ordinary_evalH hc hph σ p hb1 hb2 hxX ev hG hD pp qq hpq hq⟩

/-- **Two good points agreeing off the outside coordinates give equal ratios.** -/
theorem ordinaryValue_eq_of_agreeH (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (h : OutsideConstant L s.toNat t.toNat σ (.inl p)) :
    ∃ qq : CoordPoly L, qq ≠ 0 ∧
      ∀ {K : Type*} [Field K] (ev ev' : CoordPoly L →+* K),
        (∀ j, j ∉ outsideCoordSet L → ev (MvPolynomial.X j) = ev' (MvPolynomial.X j)) →
        ev qq ≠ 0 →
        (chartBaseG L (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat).coeff 0 ≠ 0 →
        (chartBaseG L (fun i => ev' (MvPolynomial.X i)) s.toNat t.toNat).coeff 0 ≠ 0 →
        (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
          (properRows (cellProfile L.μ.E).2.rotate)
          (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 →
        (jtK (pointAlphabet (fun i => ev' (MvPolynomial.X i)) s.toNat t.toNat)
          (properRows (cellProfile L.μ.E).2.rotate)
          (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 →
        cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
              (cellProfile L.μ.E).2 (L.μ.period + s) ≠ 0 →
        cfK (pointAlphabet (fun i => ev' (MvPolynomial.X i)) s.toNat t.toNat)
              (cellProfile L.μ.E).2 (L.μ.period + s) ≠ 0 →
        cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (p.val - L.δ) /
          cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (L.μ.period + s) =
        cfK (pointAlphabet (fun i => ev' (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (p.val - L.δ) /
          cfK (pointAlphabet (fun i => ev' (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (L.μ.period + s) := by
  obtain ⟨pp, qq, hq, hv, hval⟩ := ordinaryValue_outside_freeH hc hph σ p hb1 hb2 hxX h
  refine ⟨qq, hq, fun {K} _ ev ev' hag hqev hG hG' hD hD' hB hB' => ?_⟩
  have hp : ev pp = ev' pp := ringHom_apply_eq_of_agree ev ev' pp fun j hj =>
    hag j (fun hjo => (hv j hjo).1 hj)
  have hq' : ev qq = ev' qq := ringHom_apply_eq_of_agree ev ev' qq fun j hj =>
    hag j (fun hjo => (hv j hjo).2 hj)
  have h1 := hval ev hG hD
  have h2 := hval ev' hG' hD'
  rw [div_eq_div_iff hB hB']
  rw [← hq'] at h2
  rw [← hp] at h2
  refine mul_left_cancel₀ hqev ?_
  linear_combination (-1 : K) * (cfK (pointAlphabet (fun i => ev' (MvPolynomial.X i)) s.toNat t.toNat)
        (cellProfile L.μ.E).2 (L.μ.period + s)) * h1 +
    (cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
        (cellProfile L.μ.E).2 (L.μ.period + s)) * h2

end SkewRibbonRecognition
