-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLinearPt.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLinearPt.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLinearPt.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryPairLinear
import SkewRibbonRecognition.Cofaces.OrdinaryF1Value

/-!
# The numerator response of an active ordinary pair, at every good point, without a denominator

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`: with the intercept zero,
the first response at a numerator input is exactly `∑_g q_g x_g` in the coordinate field, so the
relation `-cf_{p-δ} = (∑_g q_g c_g) cf_{r+s}` holds at every good point `c` of every field, with no
hypothesis on a reduced denominator.

* `ordinary_PG_linear_point`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

theorem ordinary_PG_linear_point (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (hsh : OrdinaryShape L s.toNat t.toNat σ)
    (hrat : ∀ g : OutsideG L.μ.E L.μ.width, ∃ q : ℚ,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p) (.inr g)
        = (q : CoordField (LandingCoords L)))
    (hZ : OrdinaryInterceptZero L s.toNat t.toNat σ p) :
    ∃ q : OutsideG L.μ.E L.μ.width → ℚ,
      (∀ g, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p)
        (.inr g) = (q g : CoordField (LandingCoords L))) ∧
      ∀ {K : Type*} [Field K] (ev : CoordPoly L →+* K),
        (chartBaseG L (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat).coeff 0 ≠ 0 →
        (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
          (properRows (cellProfile L.μ.E).2.rotate)
          (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 →
        -cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (p.val - L.δ) =
          (∑ g, ev (algebraMap ℚ (CoordPoly L) (q g)) * ev (MvPolynomial.X (landingGC L g))) *
            cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
              (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  obtain ⟨hPP, -, -, hrem⟩ := hsh
  choose q hq using hrat
  refine ⟨q, hq, fun {K} _ ev hG hD => ?_⟩
  have hsum : ∑ j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ)
        (.inl p) j * outsideCoord (landingPC L) (landingGC L) j =
      ∑ g, (q g : CoordField (LandingCoords L)) *
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (MvPolynomial.X (landingGC L g)) := by
    rw [Fintype.sum_sum_type]
    simp only [hPP, zero_mul, Finset.sum_const_zero, zero_add, hq, outsideCoord, Sum.elim_inr]
    rfl
  have hR := hZ
  unfold OrdinaryInterceptZero at hR
  have hF : landingF₁ L s.toNat t.toNat σ (.inl p) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (∑ g, algebraMap ℚ (CoordPoly L) (q g) * MvPolynomial.X (landingGC L g)) /
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) 1 := by
    have hc' : ∀ x : ℚ, algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (algebraMap ℚ (CoordPoly L) x) = (x : CoordField (LandingCoords L)) := fun x =>
      congrArg (fun f => f x) <| RingHom.ext_rat
        ((algebraMap (CoordPoly L) (CoordField (LandingCoords L))).comp
          (algebraMap ℚ (CoordPoly L))) (Rat.castHom _)
    rw [map_one, div_one, map_sum]
    simp only [map_mul, hc']
    have := sub_eq_zero.mp hR
    rw [this, hsum]
  have h := landingF₁_inl_ordinary_eval hc hW hph σ p hb1 hb2 hxX ev hG hD
    (∑ g, algebraMap ℚ (CoordPoly L) (q g) * MvPolynomial.X (landingGC L g)) 1 hF one_ne_zero
  rw [map_one, mul_one, map_sum] at h
  simp only [map_mul] at h
  exact h

end SkewRibbonRecognition
