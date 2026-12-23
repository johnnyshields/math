-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairAffine.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairAffine.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairAffine.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryF1RationalG
import SkewRibbonRecognition.Cofaces.OrdinaryPairTarget
import SkewRibbonRecognition.Completion.ZeroReaderLinks

/-!
# The numerator response of an active ordinary pair is affine in the outside denominators

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`: "pure `PG`, actual weights,
and the absence of an active returned intercept".  With the shape of the first matrix
(`OrdinaryShape`: `PP = 0`, and `F₁ - A x` independent of the outside coordinates) and the `PG`
entries of the row `p` rational, the response `F_{1,P_p} = -cf_{p-δ}/cf_{r+s}` is, at every good
point `c`, `R(c) + ∑_g q_g c_g`, where `R = pp0/qq0` involves no outside coordinate.

* `ordinary_PG_affine`: at every good point,
  `-cf_{p-δ} · qq0 = (pp0 + qq0 · ∑_g q_g c_g) · cf_{r+s}`.
* `ordinary_PG_two_points`: at two good points agreeing off the outside coordinates, the ratios
  `cf_{p-δ} / cf_{r+s}` differ by `-∑_g q_g (c'_g - c_g)`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison Matrix

variable {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty) {s t : ℤ}
  (hph : L.μ.IsPhases s t)
include hc hW hph

/-- **The numerator response is affine in the outside denominator coordinates.** -/
theorem ordinary_PG_affine (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (hsh : OrdinaryShape L s.toNat t.toNat σ)
    (hrat : ∀ g : OutsideG L.μ.E L.μ.width, ∃ q : ℚ,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p) (.inr g)
        = (q : CoordField (LandingCoords L))) :
    ∃ (pp0 qq0 : CoordPoly L) (q : OutsideG L.μ.E L.μ.width → ℚ), qq0 ≠ 0 ∧
      (∀ j ∈ outsideCoordSet L, j ∉ pp0.vars ∧ j ∉ qq0.vars) ∧
      (∀ g, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p)
        (.inr g) = (q g : CoordField (LandingCoords L))) ∧
      (landingF₁ L s.toNat t.toNat σ (.inl p) - ∑ j, firstMatrix (landingPC L) (landingGC L)
          (landingF₁ L s.toNat t.toNat σ) (.inl p) j * outsideCoord (landingPC L) (landingGC L) j
        = algebraMap (CoordPoly L) (CoordField (LandingCoords L)) pp0 /
          algebraMap (CoordPoly L) (CoordField (LandingCoords L)) qq0) ∧
      ∀ {K : Type*} [Field K] (ev : CoordPoly L →+* K),
        (chartBaseG L (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat).coeff 0 ≠ 0 →
        (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
          (properRows (cellProfile L.μ.E).2.rotate)
          (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 →
        -cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (p.val - L.δ) * ev qq0 =
          (ev pp0 + ev qq0 * ∑ g, ev (algebraMap ℚ (CoordPoly L) (q g)) * ev (MvPolynomial.X (landingGC L g))) *
            cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
              (cellProfile L.μ.E).2 (L.μ.period + s) := by
  classical
  obtain ⟨hPP, -, -, hrem⟩ := hsh
  choose q hq using hrat
  set R : CoordField (LandingCoords L) :=
    landingF₁ L s.toNat t.toNat σ (.inl p) - ∑ j, firstMatrix (landingPC L) (landingGC L)
      (landingF₁ L s.toNat t.toNat σ) (.inl p) j * outsideCoord (landingPC L) (landingGC L) j
    with hR
  obtain ⟨pp0, qq0, hqq, hRe, hvars⟩ := exists_reduced_of_partialField_eq_zero (outsideCoordSet L)
    (a := R) (by
      rintro k ⟨j, rfl⟩
      have := hrem (.inl p) j
      rcases j with p' | g <;> simpa [outsideDer, hR] using this)
  refine ⟨pp0, qq0, q, hqq, hvars, hq, hRe, fun {K} _ ev hG hD => ?_⟩
  have hsum : ∑ j, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ)
        (.inl p) j * outsideCoord (landingPC L) (landingGC L) j =
      ∑ g, (q g : CoordField (LandingCoords L)) *
        algebraMap (CoordPoly L) (CoordField (LandingCoords L)) (MvPolynomial.X (landingGC L g)) := by
    rw [Fintype.sum_sum_type]
    simp only [hPP, zero_mul, Finset.sum_const_zero, zero_add, hq, outsideCoord, Sum.elim_inr]
    rfl
  have hF : landingF₁ L s.toNat t.toNat σ (.inl p) =
      algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (pp0 + qq0 * ∑ g, (algebraMap ℚ (CoordPoly L) (q g)) * MvPolynomial.X (landingGC L g)) /
      algebraMap (CoordPoly L) (CoordField (LandingCoords L)) qq0 := by
    have hqne : algebraMap (CoordPoly L) (CoordField (LandingCoords L)) qq0 ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (CoordPoly L) _)).mpr hqq
    have h1 : landingF₁ L s.toNat t.toNat σ (.inl p) = R + ∑ j, firstMatrix (landingPC L)
        (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p) j *
          outsideCoord (landingPC L) (landingGC L) j := by rw [hR]; ring
    have hc : ∀ x : ℚ, algebraMap (CoordPoly L) (CoordField (LandingCoords L))
        (algebraMap ℚ (CoordPoly L) x) = (x : CoordField (LandingCoords L)) := fun x =>
      congrArg (fun f => f x) <| RingHom.ext_rat ((algebraMap (CoordPoly L) (CoordField (LandingCoords L))).comp
        (algebraMap ℚ (CoordPoly L))) (Rat.castHom _)
    rw [h1, hsum, hRe, eq_div_iff hqne, map_add, map_mul, map_sum]
    simp only [map_mul, hc]
    rw [add_mul, div_mul_cancel₀ _ hqne, Finset.sum_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun g _ => by ring
  have h := landingF₁_inl_ordinary_eval hc hW hph σ p hb1 hb2 hxX ev hG hD
    (pp0 + qq0 * ∑ g, (algebraMap ℚ (CoordPoly L) (q g)) * MvPolynomial.X (landingGC L g)) qq0
    hF hqq
  rw [map_add, map_mul, map_sum] at h
  simp only [map_mul] at h
  exact h

/-- **Two good points agreeing off the outside coordinates.**  The ratios `cf_{p-δ} / cf_{r+s}`
differ by `-∑_g q_g (c'_g - c_g)`. -/
theorem ordinary_PG_two_points (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (hsh : OrdinaryShape L s.toNat t.toNat σ)
    (hrat : ∀ g : OutsideG L.μ.E L.μ.width, ∃ q : ℚ,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p) (.inr g)
        = (q : CoordField (LandingCoords L))) :
    ∃ (qq0 : CoordPoly L) (q : OutsideG L.μ.E L.μ.width → ℚ), qq0 ≠ 0 ∧
      (∀ g, firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inl p)
        (.inr g) = (q g : CoordField (LandingCoords L))) ∧
      ∀ {K : Type*} [Field K] (ev ev' : CoordPoly L →+* K),
        (∀ j, j ∉ outsideCoordSet L → ev (MvPolynomial.X j) = ev' (MvPolynomial.X j)) →
        ev qq0 ≠ 0 →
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
        cfK (pointAlphabet (fun i => ev' (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (p.val - L.δ) /
          cfK (pointAlphabet (fun i => ev' (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (L.μ.period + s) -
        cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (p.val - L.δ) /
          cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s.toNat t.toNat)
            (cellProfile L.μ.E).2 (L.μ.period + s) =
        -∑ g, ev (algebraMap ℚ (CoordPoly L) (q g)) *
          (ev' (MvPolynomial.X (landingGC L g)) - ev (MvPolynomial.X (landingGC L g))) := by
  obtain ⟨pp0, qq0, q, hqq, hv, hq, -, hval⟩ := ordinary_PG_affine hc hW hph σ p hb1 hb2 hxX hsh hrat
  refine ⟨qq0, q, hqq, hq, fun {K} _ ev ev' hag hqev hG hG' hD hD' hB hB' => ?_⟩
  have hp : ev pp0 = ev' pp0 := ringHom_apply_eq_of_agree ev ev' pp0 fun j hj =>
    hag j (fun hjo => (hv j hjo).1 hj)
  have hq' : ev qq0 = ev' qq0 := ringHom_apply_eq_of_agree ev ev' qq0 fun j hj =>
    hag j (fun hjo => (hv j hjo).2 hj)
  have hc' : ∀ x : ℚ, ev' (algebraMap ℚ (CoordPoly L) x) = ev (algebraMap ℚ (CoordPoly L) x) :=
    fun x => (ringHom_apply_eq_of_agree ev ev' (algebraMap ℚ (CoordPoly L) x)
      (fun j hj => absurd hj (by simp [MvPolynomial.algebraMap_eq]))).symm
  have h1 := hval ev hG hD
  have h2 := hval ev' hG' hD'
  rw [← hq', ← hp] at h2
  simp only [hc'] at h2
  have key : ∀ (a b P Q S : K), b ≠ 0 → Q ≠ 0 → -a * Q = (P + Q * S) * b →
      a / b = -(P / Q + S) := by
    intro a b P Q S hb hQ h
    rw [div_eq_iff hb]
    field_simp
    linear_combination (-1 : K) * h
  rw [key _ _ _ _ _ hB' (hq' ▸ hqev) h2, key _ _ _ _ _ hB hqev h1]
  have hs : ∀ (f : ℤ → K), ∑ g, ev (algebraMap ℚ (CoordPoly L) (q g)) *
      (ev' (MvPolynomial.X (landingGC L g)) - ev (MvPolynomial.X (landingGC L g))) =
      ∑ g, ev (algebraMap ℚ (CoordPoly L) (q g)) * ev' (MvPolynomial.X (landingGC L g)) -
        ∑ g, ev (algebraMap ℚ (CoordPoly L) (q g)) * ev (MvPolynomial.X (landingGC L g)) :=
    fun _ => by rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ => by ring
  rw [hs (fun _ => 0)]
  ring

end SkewRibbonRecognition
