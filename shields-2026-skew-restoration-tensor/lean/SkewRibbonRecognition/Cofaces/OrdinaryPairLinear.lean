-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLinear.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLinear.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLinear.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairAffine

/-!
# The numerator response of an active ordinary pair is linear, given the no-intercept clause

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`: "Pure `PG`, actual weights,
and the absence of an active returned intercept give `ph:ordinary-pair`".

`OrdinaryInterceptZero L s t σ p` is the absence of the intercept: the remainder
`F_{1,P_p} - ∑_j A_{pj} x_j` of the first response vanishes.  It is NOT proved here.  In the paper
the intercept is the rational constant `b_{1,P} = c_P` of the coherent form, and its weight
`g - t > 0` forces `c_P = 0`; the missing step in the tree is the clock-freeness of the intercept
(`partialField (clockCoord L s) (F₁ - A x) = 0`), which `WholeData` records for `A` only.

* `ordinary_PG_linear`: under `OrdinaryInterceptZero`, at every good point
  `-cf_{p-δ} = (∑_g q_g c_g) · cf_{r+s}` (after cancelling `ev qq0 ≠ 0`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {L : LandingData}

/-- **The absence of an active returned intercept** at the numerator row `p`: the remainder of the
first response after the outside part vanishes. -/
def OrdinaryInterceptZero (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) : Prop :=
  landingF₁ L s t σ (.inl p) - ∑ j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ)
    (.inl p) j * outsideCoord (landingPC L) (landingGC L) j = 0

variable (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ} (hph : L.μ.IsPhases s t)
include hc hW hph

theorem ordinary_PG_linear (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (hsh : OrdinaryShape L s.toNat t.toNat σ)
    (hrat : ∀ g : OutsideG L.μ.E L.μ.width, ∃ q : ℚ,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p) (.inr g)
        = (q : CoordField (LandingCoords L)))
    (hZ : OrdinaryInterceptZero L s.toNat t.toNat σ p) :
    ∃ (qq0 : CoordPoly L) (q : OutsideG L.μ.E L.μ.width → ℚ), qq0 ≠ 0 ∧
      (∀ g, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p)
        (.inr g) = (q g : CoordField (LandingCoords L))) ∧
      ∀ {K : Type*} [Field K] (ev : CoordPoly L →+* K),
        ev qq0 ≠ 0 →
        (chartBaseG L (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat).coeff 0 ≠ 0 →
        (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
          (properRows (cellProfile L.μ.E).2.rotate)
          (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 →
        -cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (p.val - L.δ) =
          (∑ g, ev (algebraMap ℚ (CoordPoly L) (q g)) * ev (MvPolynomial.X (landingGC L g))) *
            cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
              (cellProfile L.μ.E).2 (L.μ.period + s) := by
  obtain ⟨pp0, qq0, q, hqq, -, hq, hRe, hval⟩ :=
    ordinary_PG_affine hc hW hph σ p hb1 hb2 hxX hsh hrat
  have hqne : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) qq0 ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (CoordPoly L) _)).mpr hqq
  have hpp : pp0 = 0 := by
    rw [hZ] at hRe
    have := (div_eq_zero_iff.mp hRe.symm).resolve_right hqne
    exact (map_eq_zero_iff _ (IsFractionRing.injective (CoordPoly L) _)).mp this
  refine ⟨qq0, q, hqq, hq, fun {K} _ ev hqev hG hD => ?_⟩
  have h := hval ev hG hD
  rw [hpp, map_zero, zero_add] at h
  refine mul_right_cancel₀ hqev ?_
  linear_combination h

end SkewRibbonRecognition
